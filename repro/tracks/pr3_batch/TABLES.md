# Recorded GB10 paired results

## Qwen4

Probe triples (gate, vocabulary, unequal words) [[0, 248320, 0], [3, 248320, 248320], [4, 248320, 248320], [0, 248320, 0], [3, 248320, 248320], [4, 248320, 248320]]

Matrix subset per input token 2,457,681,920 MACs. Power integration is per call. Meter values are trial counter deltas. RSS is KiB and sampled device use is GiB.

|Arm|Solved /5|Refuted closed /3|Calls|Feedback|Input|Wall s|Continuation s|NVML J|Power integral J|RSS|UMA|Nominal TF|Subset TF|
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
|P0|0|0|40|736|2024|5.25132|3.34307|61.754|63.736|1840608|112.93|12.144|9.949|
|P1|2|0|39|62|1349|3.60203|1.87640|43.022|43.909|1840608|112.13|8.094|6.631|
|K4|2|0|16|0|1264|2.17898|0.45829|30.341|26.284|1840608|110.43|7.584|6.213|
|K8|5|0|21|0|1269|2.47173|0.74644|31.793|29.701|1840608|108.31|7.614|6.238|
|P3A|1|0|39|0|1287|3.43664|1.74023|40.653|41.456|1840608|105.79|7.722|6.326|
|P3L|0|0|40|0|1288|3.47165|1.78939|41.356|41.474|1840608|104.47|7.728|6.331|
|K4P1|3|0|16|16|1280|2.18053|0.49449|29.251|26.173|1840608|104.40|7.680|6.292|
|K4A|3|0|16|0|1264|2.13061|0.42956|26.500|25.736|1840608|104.57|7.584|6.213|
|K8L|5|0|21|0|1269|2.34970|0.70544|31.545|28.535|1840608|104.93|7.614|6.238|

|Arm|Feedback ratio|Continuation ratio|Wall ratio|Energy ratio|s/solve|J/solve|Weighted median/max µs|Head median/max µs|Masked|
|---|---|---|---|---|---|---|---|---|---|
|P0|1.00|1.00|1.00|1.00|NA|NA|37.65/42.98|78.82/107.55|34|
|P1|11.87|1.78|1.46|1.44|1.8010|21.511|37.70/39.78|63.14/71.55|24|
|K4|zero cost|7.29|2.41|2.04|1.0895|15.171|37.70/40.38|65.28/80.42|54|
|K8|zero cost|4.48|2.12|1.94|0.4943|6.359|36.90/91.14|67.01/148.42|150|
|P3A|zero cost|1.92|1.53|1.52|3.4366|40.653|37.73/111.20|61.06/168.45|29|
|P3L|zero cost|1.87|1.51|1.49|NA|NA|38.72/112.42|63.46/157.41|31|
|K4P1|46.00|6.76|2.41|2.11|0.7268|9.750|36.21/38.78|64.72/71.42|53|
|K4A|zero cost|7.78|2.46|2.33|0.7102|8.833|36.74/38.78|61.07/66.82|53|
|K8L|zero cost|4.74|2.23|1.96|0.4699|6.309|36.83/57.34|66.27/99.52|150|

Per-trial trajectories, A–H for commits and lower case for rejections. A stalled tile shows the highest rejected action. A star marks a checked closure.

|Task|P0|P1|K4|K8|P3A|P3L|K4P1|K4A|K8L|
|---|---|---|---|---|---|---|---|---|---|
|P01NT|Aeeff|ADbC*|ADb|ADC*|ADbC*|ADbff|ADC*|ADC*|ADC*|
|P09NT|aaBbb|adBCa|a|BCD*|aBdCf|aBdCf|a|a|BCD*|
|P47NT|AaaBb|AdcBd|ABC*|ABC*|Adfef|Adfff|ABC*|ABC*|ABC*|
|P56NT|aaBbb|adBCD*|BCD*|BCD*|adBCf|adBCf|BCD*|BCD*|BCD*|
|P62NT|Deddd|Defab|Da|Da|Daefb|Daebf|De|Da|Da|
|P65NT|ddddd|dAbcd|Ad|Ad|dAefb|dAefb|Ab|Ad|Ad|
|P73XT|eeeee|eabCd|e|Ce|eaefb|eaefb|e|e|Ce|
|P83NT|ddddd|daBAb|d|BAD*|daaaa|daaaa|d|d|BAD*|

## Muse Glimmer

Probe triples (gate, vocabulary, unequal words) [[0, 202048, 0], [3, 202048, 202047], [4, 202048, 202048], [0, 202048, 0], [3, 202048, 202048], [4, 202048, 202047]]

Matrix subset per input token 25,163,726,848 MACs. Power integration is per call. Meter values are trial counter deltas. RSS is KiB and sampled device use is GiB.

|Arm|Solved /5|Refuted closed /3|Calls|Feedback|Input|Wall s|Continuation s|NVML J|Power integral J|RSS|UMA|Nominal TF|Subset TF|
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
|P0|0|0|40|1004|2143|9.69325|6.13866|213.000|216.699|1051660|98.71|128.580|107.852|
|P1|2|0|37|58|1194|8.34267|4.73974|170.791|180.899|1051660|96.76|71.640|60.091|
|K4|3|0|21|0|1120|4.67142|1.09235|108.020|97.469|1051660|97.67|67.200|56.367|
|K8|5|0|21|0|1120|4.68459|1.09427|107.760|103.119|1051660|97.77|67.200|56.367|
|P3A|0|0|40|0|1139|6.34149|2.71022|134.583|143.022|1051660|98.04|68.340|57.323|
|P3L|0|0|40|0|1139|6.28824|2.70689|138.761|138.034|1051660|97.51|68.340|57.323|
|K4P1|4|0|20|24|1143|5.51409|1.94722|120.307|119.313|1051660|97.53|68.580|57.524|
|K4A|3|0|21|0|1120|4.71085|1.10727|107.604|103.763|1051660|97.82|67.200|56.367|
|K8L|5|0|21|0|1120|4.63727|1.08256|109.735|103.272|1051660|98.22|67.200|56.367|

|Arm|Feedback ratio|Continuation ratio|Wall ratio|Energy ratio|s/solve|J/solve|Weighted median/max µs|Head median/max µs|Masked|
|---|---|---|---|---|---|---|---|---|---|
|P0|1.00|1.00|1.00|1.00|NA|NA|38.91/94.21|77.54/189.06|36|
|P1|17.31|1.30|1.16|1.25|4.1713|85.395|38.91/97.73|63.23/144.16|25|
|K4|zero cost|5.62|2.08|1.97|1.5571|36.007|38.82/117.50|63.30/171.52|68|
|K8|zero cost|5.61|2.07|1.98|0.9369|21.552|38.82/52.61|67.26/145.18|150|
|P3A|zero cost|2.27|1.53|1.58|NA|NA|38.90/85.60|63.20/200.38|35|
|P3L|zero cost|2.27|1.54|1.54|NA|NA|38.88/116.00|63.20/186.11|35|
|K4P1|41.83|3.15|1.76|1.77|1.3785|30.077|37.02/52.22|65.25/78.46|64|
|K4A|zero cost|5.54|2.06|1.98|1.5703|35.868|38.88/122.34|63.55/166.34|68|
|K8L|zero cost|5.67|2.09|1.94|0.9275|21.947|38.78/79.14|67.30/164.86|150|

Per-trial trajectories, A–H for commits and lower case for rejections. A stalled tile shows the highest rejected action. A star marks a checked closure.

|Task|P0|P1|K4|K8|P3A|P3L|K4P1|K4A|K8L|
|---|---|---|---|---|---|---|---|---|---|
|P01NT|Aaaaa|AbcDe|ADC*|ADC*|Aeaea|Aeaea|Ab|ADC*|ADC*|
|P09NT|Bbbbb|Bbbbb|BCb|BCD*|Beafb|Bbbbb|BCD*|BCb|BCD*|
|P47NT|Aaaaa|ABC*|ABC*|ABC*|Aeaea|Aeaea|ABC*|ABC*|ABC*|
|P56NT|aaaaa|aBCD*|BCD*|BCD*|aeaea|aeaea|BCD*|BCD*|BCD*|
|P62NT|aaaaa|abcDe|Db|Db|abcDe|abcDe|Db|Db|Db|
|P65NT|Aaaaa|Abcde|Ab|Ab|Abcde|Abcde|Ab|Ab|Ab|
|P73XT|eeeee|eeeee|Cb|Cb|eeeee|eeeee|Cb|Cb|Cb|
|P83NT|aaaaa|aBcde|BAe|BAD*|aeaea|aeaea|BAD*|BAe|BAD*|

