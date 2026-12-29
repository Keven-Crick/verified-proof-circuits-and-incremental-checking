import Codec
import Rup

namespace PW
open LRAT

def u16 (b : ByteArray) (p : Nat) := atB b p + 256 * atB b (p+1)

def unpack (a : ByteArray) : Except Fault ByteArray := do
  if a.size > 124 * 65536 then throw (.inc 7)
  if a.size == 0 || a.size % 124 != 0 then throw (.bad 40)
  let mut b := ByteArray.empty
  for i in [0:a.size/124] do
    let p := 124*i
    let n := atB a p
    if n == 0 || n > 15 || (n < 15 && p+124 != a.size) then throw (.bad 41)
    if atB a (p+1) + u16 a (p+2) != 0 then throw (.bad 41)
    for j in [p+4+8*n:p+124] do
      if atB a j != 0 then throw (.bad 41)
    b := b ++ a.extract (p+4) (p+4+8*n)
  return b

def decodeSat (b : ByteArray) : Except Fault (CNF × List Step) := do
  if b.size < 8 || atB b 0 != 15 || atB b 1 != 87 || u16 b 2 != 1 then throw (.bad 42)
  let n := u16 b 4
  let m := u16 b 6
  if n > 2048 || m > 2048 then throw (.inc 6)
  let mut pos := 8
  let mut cs := []
  let mut ss : List Step := []
  for i in [0:n+m] do
    if pos+8 > b.size then throw (.bad 43)
    let op := atB b pos
    let w := u16 b (pos+2)
    let h := u16 b (pos+4)
    if atB b (pos+1) + u16 b (pos+6) != 0 then throw (.bad 44)
    pos := pos + 8
    if i ≥ n && op == 20 && h == 0 then
      ss := .del w :: ss
    else
      if (if i < n then op != 16 || h != 0 else op != 17) then throw (.bad 44)
      if w > 32 || h > 256 then throw (.inc 6)
      if pos + 8*(w+h) > b.size then throw (.bad 43)
      let mut c : Clause := []
      let mut hs := []
      for j in [0:w+h] do
        let sign := atB b (pos+1)
        let id := u16 b (pos+2)
        if u16 b (pos+4) + u16 b (pos+6) != 0 then throw (.bad 44)
        if j < w then
          if atB b pos != 18 || sign > 1 then throw (.bad 44)
          c := (id,sign == 1) :: c
        else
          if atB b pos != 19 || sign != 0 then throw (.bad 44)
          hs := id :: hs
        pos := pos + 8
      if i < n then cs := c.reverse :: cs
      else ss := .add c.reverse hs.reverse :: ss
  if pos != b.size then throw (.bad 45)
  return (cs.reverse,ss.reverse)

def wire (a : ByteArray) : Verdict :=
  match unpack a with
  | .error f => failV 0 f
  | .ok b =>
    if atB b 0 = 15 then
      match decodeSat b with
      | .error f => failV 0 f
      | .ok (cs,ss) => checkLRAT cs ss
    else packet b

def Meaning (b : ByteArray) : Prop :=
  if atB b 0 = 15 then
    ∃ cs ss, decodeSat b = .ok (cs,ss) ∧ Unsat cs
  else
    ∃ p ps, parse b = .ok (p::ps) ∧ Chain [] (p::ps) ∧ Valid (grow [] (p::ps))

theorem wireSound (h : wire a = .Accept) : ∃ b, unpack a = .ok b ∧ Meaning b := by
  unfold wire at h
  split at h
  · rename_i f _
    cases f <;> contradiction
  · rename_i b he
    refine ⟨b,he,?_⟩
    unfold Meaning
    by_cases key : atB b 0 = 15
    · rw [ite_eq_left key] at h ⊢
      split at h
      · rename_i f _
        cases f <;> contradiction
      · rename_i cs ss he'
        exact ⟨cs,ss,he',LRAT.sound cs ss h⟩
    · rw [ite_eq_right key] at h ⊢
      exact packetSound b h
end PW
#print axioms PW.wireSound
