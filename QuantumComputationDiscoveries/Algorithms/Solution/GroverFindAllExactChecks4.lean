/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import QuantumComputationDiscoveries.Algorithms.Solution.GroverFindAllExactDefs

/-!
# Pure-Kernel `decide +kernel` Leaf Module 4/6: Bellman chunks for `m = 128`

Zero-Mathlib parallel leaf module (`0` `sorry`, `0` `admit`, `0` `axiom`, `0` `native_decide`;
`decide +kernel` is checked by the kernel alone, no `Lean.ofReduceBool`).
-/

@[expose] public section

namespace QuantumComputation.Algorithms.Grover.FindAllExactVerifier

open QuantumComputation.Algorithms.Grover.FindAllExactRationalCert

theorem bell_7_0 : checkChunk 128 rowTree_128 1 pol_128_c0 = true := by decide +kernel

theorem bell_7_1 : checkChunk 128 rowTree_128 129 pol_128_c1 = true := by decide +kernel

theorem bell_7_2 : checkChunk 128 rowTree_128 257 pol_128_c2 = true := by decide +kernel

theorem bell_7_3 : checkChunk 128 rowTree_128 385 pol_128_c3 = true := by decide +kernel

theorem bell_7_4 : checkChunk 128 rowTree_128 513 pol_128_c4 = true := by decide +kernel

theorem bell_7_5 : checkChunk 128 rowTree_128 641 pol_128_c5 = true := by decide +kernel

theorem bell_7_6 : checkChunk 128 rowTree_128 769 pol_128_c6 = true := by decide +kernel

theorem bell_7_7 : checkChunk 128 rowTree_128 897 pol_128_c7 = true := by decide +kernel

end QuantumComputation.Algorithms.Grover.FindAllExactVerifier
