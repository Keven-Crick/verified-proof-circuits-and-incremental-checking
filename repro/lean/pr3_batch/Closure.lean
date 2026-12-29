import Batch
open PW
def rsP01 : List Rule := [⟨1, [2, 3]⟩, ⟨4, []⟩, ⟨3, []⟩, ⟨2, []⟩]
example : ok (⟨[1], rsP01, []⟩ : State) 0 = true := by rfl
example : (transact (⟨[1], rsP01, []⟩ : State) 0).stack = [2, 3] := by rfl
example : ok (⟨[1], rsP01, []⟩ : State) 1 = false := by rfl
example : (transact (⟨[1], rsP01, []⟩ : State) 1).stack = [1] := by rfl
example : ok (⟨[1], rsP01, []⟩ : State) 2 = false := by rfl
example : (transact (⟨[1], rsP01, []⟩ : State) 2).stack = [1] := by rfl
example : ok (⟨[1], rsP01, []⟩ : State) 3 = false := by rfl
example : (transact (⟨[1], rsP01, []⟩ : State) 3).stack = [1] := by rfl
example : ok (⟨[1], rsP01, []⟩ : State) 4 = false := by rfl
example : (transact (⟨[1], rsP01, []⟩ : State) 4).stack = [1] := by rfl
example : ok (⟨[1], rsP01, []⟩ : State) 5 = false := by rfl
example : (transact (⟨[1], rsP01, []⟩ : State) 5).stack = [1] := by rfl
example : ok (⟨[1], rsP01, []⟩ : State) 6 = false := by rfl
example : (transact (⟨[1], rsP01, []⟩ : State) 6).stack = [1] := by rfl
example : ok (⟨[1], rsP01, []⟩ : State) 7 = false := by rfl
example : (transact (⟨[1], rsP01, []⟩ : State) 7).stack = [1] := by rfl
example : ok (⟨[2, 3], rsP01, []⟩ : State) 0 = false := by rfl
example : (transact (⟨[2, 3], rsP01, []⟩ : State) 0).stack = [2, 3] := by rfl
example : ok (⟨[2, 3], rsP01, []⟩ : State) 1 = false := by rfl
example : (transact (⟨[2, 3], rsP01, []⟩ : State) 1).stack = [2, 3] := by rfl
example : ok (⟨[2, 3], rsP01, []⟩ : State) 2 = false := by rfl
example : (transact (⟨[2, 3], rsP01, []⟩ : State) 2).stack = [2, 3] := by rfl
example : ok (⟨[2, 3], rsP01, []⟩ : State) 3 = true := by rfl
example : (transact (⟨[2, 3], rsP01, []⟩ : State) 3).stack = [3] := by rfl
example : ok (⟨[2, 3], rsP01, []⟩ : State) 4 = false := by rfl
example : (transact (⟨[2, 3], rsP01, []⟩ : State) 4).stack = [2, 3] := by rfl
example : ok (⟨[2, 3], rsP01, []⟩ : State) 5 = false := by rfl
example : (transact (⟨[2, 3], rsP01, []⟩ : State) 5).stack = [2, 3] := by rfl
example : ok (⟨[2, 3], rsP01, []⟩ : State) 6 = false := by rfl
example : (transact (⟨[2, 3], rsP01, []⟩ : State) 6).stack = [2, 3] := by rfl
example : ok (⟨[2, 3], rsP01, []⟩ : State) 7 = false := by rfl
example : (transact (⟨[2, 3], rsP01, []⟩ : State) 7).stack = [2, 3] := by rfl
example : ok (⟨[3], rsP01, []⟩ : State) 0 = false := by rfl
example : (transact (⟨[3], rsP01, []⟩ : State) 0).stack = [3] := by rfl
example : ok (⟨[3], rsP01, []⟩ : State) 1 = false := by rfl
example : (transact (⟨[3], rsP01, []⟩ : State) 1).stack = [3] := by rfl
example : ok (⟨[3], rsP01, []⟩ : State) 2 = true := by rfl
example : (transact (⟨[3], rsP01, []⟩ : State) 2).stack = [] := by rfl
example : ok (⟨[3], rsP01, []⟩ : State) 3 = false := by rfl
example : (transact (⟨[3], rsP01, []⟩ : State) 3).stack = [3] := by rfl
example : ok (⟨[3], rsP01, []⟩ : State) 4 = false := by rfl
example : (transact (⟨[3], rsP01, []⟩ : State) 4).stack = [3] := by rfl
example : ok (⟨[3], rsP01, []⟩ : State) 5 = false := by rfl
example : (transact (⟨[3], rsP01, []⟩ : State) 5).stack = [3] := by rfl
example : ok (⟨[3], rsP01, []⟩ : State) 6 = false := by rfl
example : (transact (⟨[3], rsP01, []⟩ : State) 6).stack = [3] := by rfl
example : ok (⟨[3], rsP01, []⟩ : State) 7 = false := by rfl
example : (transact (⟨[3], rsP01, []⟩ : State) 7).stack = [3] := by rfl
def rsP09 : List Rule := [⟨2, []⟩, ⟨1, [4, 3]⟩, ⟨4, []⟩, ⟨3, []⟩]
example : ok (⟨[1], rsP09, []⟩ : State) 0 = false := by rfl
example : (transact (⟨[1], rsP09, []⟩ : State) 0).stack = [1] := by rfl
example : ok (⟨[1], rsP09, []⟩ : State) 1 = true := by rfl
example : (transact (⟨[1], rsP09, []⟩ : State) 1).stack = [4, 3] := by rfl
example : ok (⟨[1], rsP09, []⟩ : State) 2 = false := by rfl
example : (transact (⟨[1], rsP09, []⟩ : State) 2).stack = [1] := by rfl
example : ok (⟨[1], rsP09, []⟩ : State) 3 = false := by rfl
example : (transact (⟨[1], rsP09, []⟩ : State) 3).stack = [1] := by rfl
example : ok (⟨[1], rsP09, []⟩ : State) 4 = false := by rfl
example : (transact (⟨[1], rsP09, []⟩ : State) 4).stack = [1] := by rfl
example : ok (⟨[1], rsP09, []⟩ : State) 5 = false := by rfl
example : (transact (⟨[1], rsP09, []⟩ : State) 5).stack = [1] := by rfl
example : ok (⟨[1], rsP09, []⟩ : State) 6 = false := by rfl
example : (transact (⟨[1], rsP09, []⟩ : State) 6).stack = [1] := by rfl
example : ok (⟨[1], rsP09, []⟩ : State) 7 = false := by rfl
example : (transact (⟨[1], rsP09, []⟩ : State) 7).stack = [1] := by rfl
example : ok (⟨[4, 3], rsP09, []⟩ : State) 0 = false := by rfl
example : (transact (⟨[4, 3], rsP09, []⟩ : State) 0).stack = [4, 3] := by rfl
example : ok (⟨[4, 3], rsP09, []⟩ : State) 1 = false := by rfl
example : (transact (⟨[4, 3], rsP09, []⟩ : State) 1).stack = [4, 3] := by rfl
example : ok (⟨[4, 3], rsP09, []⟩ : State) 2 = true := by rfl
example : (transact (⟨[4, 3], rsP09, []⟩ : State) 2).stack = [3] := by rfl
example : ok (⟨[4, 3], rsP09, []⟩ : State) 3 = false := by rfl
example : (transact (⟨[4, 3], rsP09, []⟩ : State) 3).stack = [4, 3] := by rfl
example : ok (⟨[4, 3], rsP09, []⟩ : State) 4 = false := by rfl
example : (transact (⟨[4, 3], rsP09, []⟩ : State) 4).stack = [4, 3] := by rfl
example : ok (⟨[4, 3], rsP09, []⟩ : State) 5 = false := by rfl
example : (transact (⟨[4, 3], rsP09, []⟩ : State) 5).stack = [4, 3] := by rfl
example : ok (⟨[4, 3], rsP09, []⟩ : State) 6 = false := by rfl
example : (transact (⟨[4, 3], rsP09, []⟩ : State) 6).stack = [4, 3] := by rfl
example : ok (⟨[4, 3], rsP09, []⟩ : State) 7 = false := by rfl
example : (transact (⟨[4, 3], rsP09, []⟩ : State) 7).stack = [4, 3] := by rfl
example : ok (⟨[3], rsP09, []⟩ : State) 0 = false := by rfl
example : (transact (⟨[3], rsP09, []⟩ : State) 0).stack = [3] := by rfl
example : ok (⟨[3], rsP09, []⟩ : State) 1 = false := by rfl
example : (transact (⟨[3], rsP09, []⟩ : State) 1).stack = [3] := by rfl
example : ok (⟨[3], rsP09, []⟩ : State) 2 = false := by rfl
example : (transact (⟨[3], rsP09, []⟩ : State) 2).stack = [3] := by rfl
example : ok (⟨[3], rsP09, []⟩ : State) 3 = true := by rfl
example : (transact (⟨[3], rsP09, []⟩ : State) 3).stack = [] := by rfl
example : ok (⟨[3], rsP09, []⟩ : State) 4 = false := by rfl
example : (transact (⟨[3], rsP09, []⟩ : State) 4).stack = [3] := by rfl
example : ok (⟨[3], rsP09, []⟩ : State) 5 = false := by rfl
example : (transact (⟨[3], rsP09, []⟩ : State) 5).stack = [3] := by rfl
example : ok (⟨[3], rsP09, []⟩ : State) 6 = false := by rfl
example : (transact (⟨[3], rsP09, []⟩ : State) 6).stack = [3] := by rfl
example : ok (⟨[3], rsP09, []⟩ : State) 7 = false := by rfl
example : (transact (⟨[3], rsP09, []⟩ : State) 7).stack = [3] := by rfl
def rsP47 : List Rule := [⟨3, [2, 4]⟩, ⟨2, []⟩, ⟨4, []⟩, ⟨1, []⟩]
example : ok (⟨[3], rsP47, []⟩ : State) 0 = true := by rfl
example : (transact (⟨[3], rsP47, []⟩ : State) 0).stack = [2, 4] := by rfl
example : ok (⟨[3], rsP47, []⟩ : State) 1 = false := by rfl
example : (transact (⟨[3], rsP47, []⟩ : State) 1).stack = [3] := by rfl
example : ok (⟨[3], rsP47, []⟩ : State) 2 = false := by rfl
example : (transact (⟨[3], rsP47, []⟩ : State) 2).stack = [3] := by rfl
example : ok (⟨[3], rsP47, []⟩ : State) 3 = false := by rfl
example : (transact (⟨[3], rsP47, []⟩ : State) 3).stack = [3] := by rfl
example : ok (⟨[3], rsP47, []⟩ : State) 4 = false := by rfl
example : (transact (⟨[3], rsP47, []⟩ : State) 4).stack = [3] := by rfl
example : ok (⟨[3], rsP47, []⟩ : State) 5 = false := by rfl
example : (transact (⟨[3], rsP47, []⟩ : State) 5).stack = [3] := by rfl
example : ok (⟨[3], rsP47, []⟩ : State) 6 = false := by rfl
example : (transact (⟨[3], rsP47, []⟩ : State) 6).stack = [3] := by rfl
example : ok (⟨[3], rsP47, []⟩ : State) 7 = false := by rfl
example : (transact (⟨[3], rsP47, []⟩ : State) 7).stack = [3] := by rfl
example : ok (⟨[2, 4], rsP47, []⟩ : State) 0 = false := by rfl
example : (transact (⟨[2, 4], rsP47, []⟩ : State) 0).stack = [2, 4] := by rfl
example : ok (⟨[2, 4], rsP47, []⟩ : State) 1 = true := by rfl
example : (transact (⟨[2, 4], rsP47, []⟩ : State) 1).stack = [4] := by rfl
example : ok (⟨[2, 4], rsP47, []⟩ : State) 2 = false := by rfl
example : (transact (⟨[2, 4], rsP47, []⟩ : State) 2).stack = [2, 4] := by rfl
example : ok (⟨[2, 4], rsP47, []⟩ : State) 3 = false := by rfl
example : (transact (⟨[2, 4], rsP47, []⟩ : State) 3).stack = [2, 4] := by rfl
example : ok (⟨[2, 4], rsP47, []⟩ : State) 4 = false := by rfl
example : (transact (⟨[2, 4], rsP47, []⟩ : State) 4).stack = [2, 4] := by rfl
example : ok (⟨[2, 4], rsP47, []⟩ : State) 5 = false := by rfl
example : (transact (⟨[2, 4], rsP47, []⟩ : State) 5).stack = [2, 4] := by rfl
example : ok (⟨[2, 4], rsP47, []⟩ : State) 6 = false := by rfl
example : (transact (⟨[2, 4], rsP47, []⟩ : State) 6).stack = [2, 4] := by rfl
example : ok (⟨[2, 4], rsP47, []⟩ : State) 7 = false := by rfl
example : (transact (⟨[2, 4], rsP47, []⟩ : State) 7).stack = [2, 4] := by rfl
example : ok (⟨[4], rsP47, []⟩ : State) 0 = false := by rfl
example : (transact (⟨[4], rsP47, []⟩ : State) 0).stack = [4] := by rfl
example : ok (⟨[4], rsP47, []⟩ : State) 1 = false := by rfl
example : (transact (⟨[4], rsP47, []⟩ : State) 1).stack = [4] := by rfl
example : ok (⟨[4], rsP47, []⟩ : State) 2 = true := by rfl
example : (transact (⟨[4], rsP47, []⟩ : State) 2).stack = [] := by rfl
example : ok (⟨[4], rsP47, []⟩ : State) 3 = false := by rfl
example : (transact (⟨[4], rsP47, []⟩ : State) 3).stack = [4] := by rfl
example : ok (⟨[4], rsP47, []⟩ : State) 4 = false := by rfl
example : (transact (⟨[4], rsP47, []⟩ : State) 4).stack = [4] := by rfl
example : ok (⟨[4], rsP47, []⟩ : State) 5 = false := by rfl
example : (transact (⟨[4], rsP47, []⟩ : State) 5).stack = [4] := by rfl
example : ok (⟨[4], rsP47, []⟩ : State) 6 = false := by rfl
example : (transact (⟨[4], rsP47, []⟩ : State) 6).stack = [4] := by rfl
example : ok (⟨[4], rsP47, []⟩ : State) 7 = false := by rfl
example : (transact (⟨[4], rsP47, []⟩ : State) 7).stack = [4] := by rfl
def rsP56 : List Rule := [⟨4, []⟩, ⟨1, [3, 2]⟩, ⟨3, []⟩, ⟨2, []⟩]
example : ok (⟨[1], rsP56, []⟩ : State) 0 = false := by rfl
example : (transact (⟨[1], rsP56, []⟩ : State) 0).stack = [1] := by rfl
example : ok (⟨[1], rsP56, []⟩ : State) 1 = true := by rfl
example : (transact (⟨[1], rsP56, []⟩ : State) 1).stack = [3, 2] := by rfl
example : ok (⟨[1], rsP56, []⟩ : State) 2 = false := by rfl
example : (transact (⟨[1], rsP56, []⟩ : State) 2).stack = [1] := by rfl
example : ok (⟨[1], rsP56, []⟩ : State) 3 = false := by rfl
example : (transact (⟨[1], rsP56, []⟩ : State) 3).stack = [1] := by rfl
example : ok (⟨[1], rsP56, []⟩ : State) 4 = false := by rfl
example : (transact (⟨[1], rsP56, []⟩ : State) 4).stack = [1] := by rfl
example : ok (⟨[1], rsP56, []⟩ : State) 5 = false := by rfl
example : (transact (⟨[1], rsP56, []⟩ : State) 5).stack = [1] := by rfl
example : ok (⟨[1], rsP56, []⟩ : State) 6 = false := by rfl
example : (transact (⟨[1], rsP56, []⟩ : State) 6).stack = [1] := by rfl
example : ok (⟨[1], rsP56, []⟩ : State) 7 = false := by rfl
example : (transact (⟨[1], rsP56, []⟩ : State) 7).stack = [1] := by rfl
example : ok (⟨[3, 2], rsP56, []⟩ : State) 0 = false := by rfl
example : (transact (⟨[3, 2], rsP56, []⟩ : State) 0).stack = [3, 2] := by rfl
example : ok (⟨[3, 2], rsP56, []⟩ : State) 1 = false := by rfl
example : (transact (⟨[3, 2], rsP56, []⟩ : State) 1).stack = [3, 2] := by rfl
example : ok (⟨[3, 2], rsP56, []⟩ : State) 2 = true := by rfl
example : (transact (⟨[3, 2], rsP56, []⟩ : State) 2).stack = [2] := by rfl
example : ok (⟨[3, 2], rsP56, []⟩ : State) 3 = false := by rfl
example : (transact (⟨[3, 2], rsP56, []⟩ : State) 3).stack = [3, 2] := by rfl
example : ok (⟨[3, 2], rsP56, []⟩ : State) 4 = false := by rfl
example : (transact (⟨[3, 2], rsP56, []⟩ : State) 4).stack = [3, 2] := by rfl
example : ok (⟨[3, 2], rsP56, []⟩ : State) 5 = false := by rfl
example : (transact (⟨[3, 2], rsP56, []⟩ : State) 5).stack = [3, 2] := by rfl
example : ok (⟨[3, 2], rsP56, []⟩ : State) 6 = false := by rfl
example : (transact (⟨[3, 2], rsP56, []⟩ : State) 6).stack = [3, 2] := by rfl
example : ok (⟨[3, 2], rsP56, []⟩ : State) 7 = false := by rfl
example : (transact (⟨[3, 2], rsP56, []⟩ : State) 7).stack = [3, 2] := by rfl
example : ok (⟨[2], rsP56, []⟩ : State) 0 = false := by rfl
example : (transact (⟨[2], rsP56, []⟩ : State) 0).stack = [2] := by rfl
example : ok (⟨[2], rsP56, []⟩ : State) 1 = false := by rfl
example : (transact (⟨[2], rsP56, []⟩ : State) 1).stack = [2] := by rfl
example : ok (⟨[2], rsP56, []⟩ : State) 2 = false := by rfl
example : (transact (⟨[2], rsP56, []⟩ : State) 2).stack = [2] := by rfl
example : ok (⟨[2], rsP56, []⟩ : State) 3 = true := by rfl
example : (transact (⟨[2], rsP56, []⟩ : State) 3).stack = [] := by rfl
example : ok (⟨[2], rsP56, []⟩ : State) 4 = false := by rfl
example : (transact (⟨[2], rsP56, []⟩ : State) 4).stack = [2] := by rfl
example : ok (⟨[2], rsP56, []⟩ : State) 5 = false := by rfl
example : (transact (⟨[2], rsP56, []⟩ : State) 5).stack = [2] := by rfl
example : ok (⟨[2], rsP56, []⟩ : State) 6 = false := by rfl
example : (transact (⟨[2], rsP56, []⟩ : State) 6).stack = [2] := by rfl
example : ok (⟨[2], rsP56, []⟩ : State) 7 = false := by rfl
example : (transact (⟨[2], rsP56, []⟩ : State) 7).stack = [2] := by rfl
def rsP62 : List Rule := [⟨1, []⟩, ⟨3, []⟩, ⟨4, []⟩, ⟨2, [5]⟩]
example : ok (⟨[2], rsP62, []⟩ : State) 0 = false := by rfl
example : (transact (⟨[2], rsP62, []⟩ : State) 0).stack = [2] := by rfl
example : ok (⟨[2], rsP62, []⟩ : State) 1 = false := by rfl
example : (transact (⟨[2], rsP62, []⟩ : State) 1).stack = [2] := by rfl
example : ok (⟨[2], rsP62, []⟩ : State) 2 = false := by rfl
example : (transact (⟨[2], rsP62, []⟩ : State) 2).stack = [2] := by rfl
example : ok (⟨[2], rsP62, []⟩ : State) 3 = true := by rfl
example : (transact (⟨[2], rsP62, []⟩ : State) 3).stack = [5] := by rfl
example : ok (⟨[2], rsP62, []⟩ : State) 4 = false := by rfl
example : (transact (⟨[2], rsP62, []⟩ : State) 4).stack = [2] := by rfl
example : ok (⟨[2], rsP62, []⟩ : State) 5 = false := by rfl
example : (transact (⟨[2], rsP62, []⟩ : State) 5).stack = [2] := by rfl
example : ok (⟨[2], rsP62, []⟩ : State) 6 = false := by rfl
example : (transact (⟨[2], rsP62, []⟩ : State) 6).stack = [2] := by rfl
example : ok (⟨[2], rsP62, []⟩ : State) 7 = false := by rfl
example : (transact (⟨[2], rsP62, []⟩ : State) 7).stack = [2] := by rfl
example : ok (⟨[5], rsP62, []⟩ : State) 0 = false := by rfl
example : (transact (⟨[5], rsP62, []⟩ : State) 0).stack = [5] := by rfl
example : ok (⟨[5], rsP62, []⟩ : State) 1 = false := by rfl
example : (transact (⟨[5], rsP62, []⟩ : State) 1).stack = [5] := by rfl
example : ok (⟨[5], rsP62, []⟩ : State) 2 = false := by rfl
example : (transact (⟨[5], rsP62, []⟩ : State) 2).stack = [5] := by rfl
example : ok (⟨[5], rsP62, []⟩ : State) 3 = false := by rfl
example : (transact (⟨[5], rsP62, []⟩ : State) 3).stack = [5] := by rfl
example : ok (⟨[5], rsP62, []⟩ : State) 4 = false := by rfl
example : (transact (⟨[5], rsP62, []⟩ : State) 4).stack = [5] := by rfl
example : ok (⟨[5], rsP62, []⟩ : State) 5 = false := by rfl
example : (transact (⟨[5], rsP62, []⟩ : State) 5).stack = [5] := by rfl
example : ok (⟨[5], rsP62, []⟩ : State) 6 = false := by rfl
example : (transact (⟨[5], rsP62, []⟩ : State) 6).stack = [5] := by rfl
example : ok (⟨[5], rsP62, []⟩ : State) 7 = false := by rfl
example : (transact (⟨[5], rsP62, []⟩ : State) 7).stack = [5] := by rfl
def rsP65 : List Rule := [⟨4, [2]⟩, ⟨3, []⟩, ⟨1, []⟩, ⟨5, []⟩]
example : ok (⟨[4], rsP65, []⟩ : State) 0 = true := by rfl
example : (transact (⟨[4], rsP65, []⟩ : State) 0).stack = [2] := by rfl
example : ok (⟨[4], rsP65, []⟩ : State) 1 = false := by rfl
example : (transact (⟨[4], rsP65, []⟩ : State) 1).stack = [4] := by rfl
example : ok (⟨[4], rsP65, []⟩ : State) 2 = false := by rfl
example : (transact (⟨[4], rsP65, []⟩ : State) 2).stack = [4] := by rfl
example : ok (⟨[4], rsP65, []⟩ : State) 3 = false := by rfl
example : (transact (⟨[4], rsP65, []⟩ : State) 3).stack = [4] := by rfl
example : ok (⟨[4], rsP65, []⟩ : State) 4 = false := by rfl
example : (transact (⟨[4], rsP65, []⟩ : State) 4).stack = [4] := by rfl
example : ok (⟨[4], rsP65, []⟩ : State) 5 = false := by rfl
example : (transact (⟨[4], rsP65, []⟩ : State) 5).stack = [4] := by rfl
example : ok (⟨[4], rsP65, []⟩ : State) 6 = false := by rfl
example : (transact (⟨[4], rsP65, []⟩ : State) 6).stack = [4] := by rfl
example : ok (⟨[4], rsP65, []⟩ : State) 7 = false := by rfl
example : (transact (⟨[4], rsP65, []⟩ : State) 7).stack = [4] := by rfl
example : ok (⟨[2], rsP65, []⟩ : State) 0 = false := by rfl
example : (transact (⟨[2], rsP65, []⟩ : State) 0).stack = [2] := by rfl
example : ok (⟨[2], rsP65, []⟩ : State) 1 = false := by rfl
example : (transact (⟨[2], rsP65, []⟩ : State) 1).stack = [2] := by rfl
example : ok (⟨[2], rsP65, []⟩ : State) 2 = false := by rfl
example : (transact (⟨[2], rsP65, []⟩ : State) 2).stack = [2] := by rfl
example : ok (⟨[2], rsP65, []⟩ : State) 3 = false := by rfl
example : (transact (⟨[2], rsP65, []⟩ : State) 3).stack = [2] := by rfl
example : ok (⟨[2], rsP65, []⟩ : State) 4 = false := by rfl
example : (transact (⟨[2], rsP65, []⟩ : State) 4).stack = [2] := by rfl
example : ok (⟨[2], rsP65, []⟩ : State) 5 = false := by rfl
example : (transact (⟨[2], rsP65, []⟩ : State) 5).stack = [2] := by rfl
example : ok (⟨[2], rsP65, []⟩ : State) 6 = false := by rfl
example : (transact (⟨[2], rsP65, []⟩ : State) 6).stack = [2] := by rfl
example : ok (⟨[2], rsP65, []⟩ : State) 7 = false := by rfl
example : (transact (⟨[2], rsP65, []⟩ : State) 7).stack = [2] := by rfl
def rsP73 : List Rule := [⟨2, []⟩, ⟨1, []⟩, ⟨4, [3]⟩, ⟨5, []⟩]
example : ok (⟨[4], rsP73, []⟩ : State) 0 = false := by rfl
example : (transact (⟨[4], rsP73, []⟩ : State) 0).stack = [4] := by rfl
example : ok (⟨[4], rsP73, []⟩ : State) 1 = false := by rfl
example : (transact (⟨[4], rsP73, []⟩ : State) 1).stack = [4] := by rfl
example : ok (⟨[4], rsP73, []⟩ : State) 2 = true := by rfl
example : (transact (⟨[4], rsP73, []⟩ : State) 2).stack = [3] := by rfl
example : ok (⟨[4], rsP73, []⟩ : State) 3 = false := by rfl
example : (transact (⟨[4], rsP73, []⟩ : State) 3).stack = [4] := by rfl
example : ok (⟨[4], rsP73, []⟩ : State) 4 = false := by rfl
example : (transact (⟨[4], rsP73, []⟩ : State) 4).stack = [4] := by rfl
example : ok (⟨[4], rsP73, []⟩ : State) 5 = false := by rfl
example : (transact (⟨[4], rsP73, []⟩ : State) 5).stack = [4] := by rfl
example : ok (⟨[4], rsP73, []⟩ : State) 6 = false := by rfl
example : (transact (⟨[4], rsP73, []⟩ : State) 6).stack = [4] := by rfl
example : ok (⟨[4], rsP73, []⟩ : State) 7 = false := by rfl
example : (transact (⟨[4], rsP73, []⟩ : State) 7).stack = [4] := by rfl
example : ok (⟨[3], rsP73, []⟩ : State) 0 = false := by rfl
example : (transact (⟨[3], rsP73, []⟩ : State) 0).stack = [3] := by rfl
example : ok (⟨[3], rsP73, []⟩ : State) 1 = false := by rfl
example : (transact (⟨[3], rsP73, []⟩ : State) 1).stack = [3] := by rfl
example : ok (⟨[3], rsP73, []⟩ : State) 2 = false := by rfl
example : (transact (⟨[3], rsP73, []⟩ : State) 2).stack = [3] := by rfl
example : ok (⟨[3], rsP73, []⟩ : State) 3 = false := by rfl
example : (transact (⟨[3], rsP73, []⟩ : State) 3).stack = [3] := by rfl
example : ok (⟨[3], rsP73, []⟩ : State) 4 = false := by rfl
example : (transact (⟨[3], rsP73, []⟩ : State) 4).stack = [3] := by rfl
example : ok (⟨[3], rsP73, []⟩ : State) 5 = false := by rfl
example : (transact (⟨[3], rsP73, []⟩ : State) 5).stack = [3] := by rfl
example : ok (⟨[3], rsP73, []⟩ : State) 6 = false := by rfl
example : (transact (⟨[3], rsP73, []⟩ : State) 6).stack = [3] := by rfl
example : ok (⟨[3], rsP73, []⟩ : State) 7 = false := by rfl
example : (transact (⟨[3], rsP73, []⟩ : State) 7).stack = [3] := by rfl
def rsP83 : List Rule := [⟨3, []⟩, ⟨2, [3, 1]⟩, ⟨4, []⟩, ⟨1, []⟩]
example : ok (⟨[2], rsP83, []⟩ : State) 0 = false := by rfl
example : (transact (⟨[2], rsP83, []⟩ : State) 0).stack = [2] := by rfl
example : ok (⟨[2], rsP83, []⟩ : State) 1 = true := by rfl
example : (transact (⟨[2], rsP83, []⟩ : State) 1).stack = [3, 1] := by rfl
example : ok (⟨[2], rsP83, []⟩ : State) 2 = false := by rfl
example : (transact (⟨[2], rsP83, []⟩ : State) 2).stack = [2] := by rfl
example : ok (⟨[2], rsP83, []⟩ : State) 3 = false := by rfl
example : (transact (⟨[2], rsP83, []⟩ : State) 3).stack = [2] := by rfl
example : ok (⟨[2], rsP83, []⟩ : State) 4 = false := by rfl
example : (transact (⟨[2], rsP83, []⟩ : State) 4).stack = [2] := by rfl
example : ok (⟨[2], rsP83, []⟩ : State) 5 = false := by rfl
example : (transact (⟨[2], rsP83, []⟩ : State) 5).stack = [2] := by rfl
example : ok (⟨[2], rsP83, []⟩ : State) 6 = false := by rfl
example : (transact (⟨[2], rsP83, []⟩ : State) 6).stack = [2] := by rfl
example : ok (⟨[2], rsP83, []⟩ : State) 7 = false := by rfl
example : (transact (⟨[2], rsP83, []⟩ : State) 7).stack = [2] := by rfl
example : ok (⟨[3, 1], rsP83, []⟩ : State) 0 = true := by rfl
example : (transact (⟨[3, 1], rsP83, []⟩ : State) 0).stack = [1] := by rfl
example : ok (⟨[3, 1], rsP83, []⟩ : State) 1 = false := by rfl
example : (transact (⟨[3, 1], rsP83, []⟩ : State) 1).stack = [3, 1] := by rfl
example : ok (⟨[3, 1], rsP83, []⟩ : State) 2 = false := by rfl
example : (transact (⟨[3, 1], rsP83, []⟩ : State) 2).stack = [3, 1] := by rfl
example : ok (⟨[3, 1], rsP83, []⟩ : State) 3 = false := by rfl
example : (transact (⟨[3, 1], rsP83, []⟩ : State) 3).stack = [3, 1] := by rfl
example : ok (⟨[3, 1], rsP83, []⟩ : State) 4 = false := by rfl
example : (transact (⟨[3, 1], rsP83, []⟩ : State) 4).stack = [3, 1] := by rfl
example : ok (⟨[3, 1], rsP83, []⟩ : State) 5 = false := by rfl
example : (transact (⟨[3, 1], rsP83, []⟩ : State) 5).stack = [3, 1] := by rfl
example : ok (⟨[3, 1], rsP83, []⟩ : State) 6 = false := by rfl
example : (transact (⟨[3, 1], rsP83, []⟩ : State) 6).stack = [3, 1] := by rfl
example : ok (⟨[3, 1], rsP83, []⟩ : State) 7 = false := by rfl
example : (transact (⟨[3, 1], rsP83, []⟩ : State) 7).stack = [3, 1] := by rfl
example : ok (⟨[1], rsP83, []⟩ : State) 0 = false := by rfl
example : (transact (⟨[1], rsP83, []⟩ : State) 0).stack = [1] := by rfl
example : ok (⟨[1], rsP83, []⟩ : State) 1 = false := by rfl
example : (transact (⟨[1], rsP83, []⟩ : State) 1).stack = [1] := by rfl
example : ok (⟨[1], rsP83, []⟩ : State) 2 = false := by rfl
example : (transact (⟨[1], rsP83, []⟩ : State) 2).stack = [1] := by rfl
example : ok (⟨[1], rsP83, []⟩ : State) 3 = true := by rfl
example : (transact (⟨[1], rsP83, []⟩ : State) 3).stack = [] := by rfl
example : ok (⟨[1], rsP83, []⟩ : State) 4 = false := by rfl
example : (transact (⟨[1], rsP83, []⟩ : State) 4).stack = [1] := by rfl
example : ok (⟨[1], rsP83, []⟩ : State) 5 = false := by rfl
example : (transact (⟨[1], rsP83, []⟩ : State) 5).stack = [1] := by rfl
example : ok (⟨[1], rsP83, []⟩ : State) 6 = false := by rfl
example : (transact (⟨[1], rsP83, []⟩ : State) 6).stack = [1] := by rfl
example : ok (⟨[1], rsP83, []⟩ : State) 7 = false := by rfl
example : (transact (⟨[1], rsP83, []⟩ : State) 7).stack = [1] := by rfl
