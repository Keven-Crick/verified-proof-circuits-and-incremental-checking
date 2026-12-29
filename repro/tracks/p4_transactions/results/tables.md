## Measured live paths

|Session|Calls|Ports used|Proof state B|Host peak KiB|Wall s|GB10 J|Forward median ms|Check median µs|Sum of checks ms|FFN TF est.|
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|m10|30|9|1072|989428|2.5492|35.293|83.436|39.78|0.765|1.244|
|m50|70|26|1104|989428|5.7254|99.079|80.512|28.63|2.181|2.903|
|m200|185|35|1264|989428|16.2866|272.248|87.093|30.20|15.601|7.671|
|m1000|705|41|2064|992164|62.0969|1030.084|87.170|24.42|32.707|29.234|
|q10|30|6|48|1741036|1.3661|14.595|44.026|32.80|0.459|0.060|
|q50|70|27|48|1741036|3.1160|32.624|44.246|24.83|1.580|0.141|
|q200|185|37|48|1741036|8.3824|87.288|44.731|25.02|8.812|0.372|
|q1000|705|50|48|1741816|30.0436|318.263|42.610|18.57|24.734|1.419|

## Matched trajectory replays

All times in microseconds per complete trajectory. GPU energy in millijoules per trajectory. I and F mean incremental and full. Ratios are medians of paired F/I values.

|Session|CUDA I|CUDA F|Time ×|GB10 I|GB10 F|Energy ×|RV32 I|RV32 F|Time ×|
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|m10|17.94|39.83|2.22|0.1323|0.2984|2.22|0.11|0.53|4.86|
|m50|36.38|431.67|11.71|0.2763|3.3261|11.90|0.40|8.90|21.83|
|m200|91.79|5600.14|61.01|0.6997|42.5755|60.75|1.54|119.47|77.61|
|m1000|361.54|132136.99|365.26|2.7557|1003.7114|364.24|6.93|2702.74|389.85|
|q10|16.42|37.86|2.32|0.1244|0.2890|2.32|0.11|0.53|4.82|
|q50|37.09|428.91|11.45|0.2932|3.3496|11.43|0.41|8.79|21.72|
|q200|97.12|5588.63|57.76|0.7569|43.5255|58.51|1.56|153.09|97.05|
|q1000|373.59|132000.33|356.73|2.8723|1014.1586|357.07|6.98|2704.58|387.96|

## Per-attempt synchronization control

Same top-token IDs, deltas and kernel boundaries as the live proof head. Both variants return and compare every 32-byte receipt. Times and energies cover a whole trajectory.

|Session|I ms|F ms|Time ×|GB10 I mJ|GB10 F mJ|Energy ×|I state B|F history B|
|---|---:|---:|---:|---:|---:|---:|---:|---:|
|m10|0.224|0.320|1.50|1.831|2.562|1.50|1072|44|
|m50|0.914|2.093|2.51|7.090|16.868|2.51|1104|204|
|m200|4.641|18.616|4.53|37.212|149.725|4.53|1264|804|
|m1000|15.478|300.906|19.84|120.830|2356.175|19.84|2064|4004|
|q10|0.216|0.311|1.45|1.724|2.479|1.44|48|44|
|q50|0.867|2.119|2.44|6.791|16.545|2.44|48|204|
|q200|3.845|18.394|4.96|30.412|145.249|4.96|48|804|
|q1000|16.499|289.286|17.84|130.833|2292.888|17.84|48|4004|

## Shared trace accounting

|L|Rejects|Model calls|Checked terms I|Checked terms F|Visits ×|Fresh positions¹|CUDA buffer B|RV used B|
|---|---:|---:|---:|---:|---:|---:|---:|---:|
|10|5|30|15|85|5.67|246|77280|504|
|50|10|70|60|1555|25.92|2131|78720|1944|
|200|20|185|220|22200|100.91|20471|83840|7064|
|1000|50|705|1050|526000|500.95|370551|110400|33624|

¹ Counterfactual token positions if every attempt reread the complete neural transcript plus a final one-token consume. The measured proof replays instead hold the transcript fixed.

## Loading and enrollment

|Job|Cold load s|Job J|Approval µs for 1,650|1 pack ms|10 packs ms|50 packs ms|
|---|---:|---:|---:|---:|---:|---:|
|m-short|18.492|540.862|255.92|0.401|2.037|9.824|
|m-long|6.606|1079.534|458.81|0.476|1.995|9.340|
|q-short|8.925|206.610|340.48|0.393|2.162|10.207|
|q-long|8.381|382.017|199.67|0.371|1.886|8.839|
|bench|—|—|374.07|0.374|1.952|9.740|
