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
# Pure-Kernel `decide +kernel` Leaf Module 2/6: Bellman chunks for `m = 1, 2, 4, 8, 16`

Zero-Mathlib parallel leaf module (`0` `sorry`, `0` `admit`, `0` `axiom`, `0` `native_decide`;
`decide +kernel` is checked by the kernel alone, no `Lean.ofReduceBool`).
-/

@[expose] public section

namespace QuantumComputation.Algorithms.Grover.FindAllExactVerifier

open QuantumComputation.Algorithms.Grover.FindAllExactRationalCert

theorem bell_0_0 : checkChunk 1 rowTree_1 1 pol_1_c0 = true := by decide +kernel

theorem bell_0_1 : checkChunk 1 rowTree_1 129 pol_1_c1 = true := by decide +kernel

theorem bell_0_2 : checkChunk 1 rowTree_1 257 pol_1_c2 = true := by decide +kernel

theorem bell_0_3 : checkChunk 1 rowTree_1 385 pol_1_c3 = true := by decide +kernel

theorem bell_0_4 : checkChunk 1 rowTree_1 513 pol_1_c4 = true := by decide +kernel

theorem bell_0_5 : checkChunk 1 rowTree_1 641 pol_1_c5 = true := by decide +kernel

theorem bell_0_6 : checkChunk 1 rowTree_1 769 pol_1_c6 = true := by decide +kernel

theorem bell_0_7 : checkChunk 1 rowTree_1 897 pol_1_c7 = true := by decide +kernel

theorem bell_1_0 : checkChunk 2 rowTree_2 1 pol_2_c0 = true := by decide +kernel

theorem bell_1_1 : checkChunk 2 rowTree_2 129 pol_2_c1 = true := by decide +kernel

theorem bell_1_2 : checkChunk 2 rowTree_2 257 pol_2_c2 = true := by decide +kernel

theorem bell_1_3 : checkChunk 2 rowTree_2 385 pol_2_c3 = true := by decide +kernel

theorem bell_1_4 : checkChunk 2 rowTree_2 513 pol_2_c4 = true := by decide +kernel

theorem bell_1_5 : checkChunk 2 rowTree_2 641 pol_2_c5 = true := by decide +kernel

theorem bell_1_6 : checkChunk 2 rowTree_2 769 pol_2_c6 = true := by decide +kernel

theorem bell_1_7 : checkChunk 2 rowTree_2 897 pol_2_c7 = true := by decide +kernel

theorem bell_2_0 : checkChunk 4 rowTree_4 1 pol_4_c0 = true := by decide +kernel

theorem bell_2_1 : checkChunk 4 rowTree_4 129 pol_4_c1 = true := by decide +kernel

theorem bell_2_2 : checkChunk 4 rowTree_4 257 pol_4_c2 = true := by decide +kernel

theorem bell_2_3 : checkChunk 4 rowTree_4 385 pol_4_c3 = true := by decide +kernel

theorem bell_2_4 : checkChunk 4 rowTree_4 513 pol_4_c4 = true := by decide +kernel

theorem bell_2_5 : checkChunk 4 rowTree_4 641 pol_4_c5 = true := by decide +kernel

theorem bell_2_6 : checkChunk 4 rowTree_4 769 pol_4_c6 = true := by decide +kernel

theorem bell_2_7 : checkChunk 4 rowTree_4 897 pol_4_c7 = true := by decide +kernel

theorem bell_3_0 : checkChunk 8 rowTree_8 1 pol_8_c0 = true := by decide +kernel

theorem bell_3_1 : checkChunk 8 rowTree_8 129 pol_8_c1 = true := by decide +kernel

theorem bell_3_2 : checkChunk 8 rowTree_8 257 pol_8_c2 = true := by decide +kernel

theorem bell_3_3 : checkChunk 8 rowTree_8 385 pol_8_c3 = true := by decide +kernel

theorem bell_3_4 : checkChunk 8 rowTree_8 513 pol_8_c4 = true := by decide +kernel

theorem bell_3_5 : checkChunk 8 rowTree_8 641 pol_8_c5 = true := by decide +kernel

theorem bell_3_6 : checkChunk 8 rowTree_8 769 pol_8_c6 = true := by decide +kernel

theorem bell_3_7 : checkChunk 8 rowTree_8 897 pol_8_c7 = true := by decide +kernel

theorem bell_4_0 : checkChunk 16 rowTree_16 1 pol_16_c0 = true := by decide +kernel

theorem bell_4_1 : checkChunk 16 rowTree_16 129 pol_16_c1 = true := by decide +kernel

theorem bell_4_2 : checkChunk 16 rowTree_16 257 pol_16_c2 = true := by decide +kernel

theorem bell_4_3 : checkChunk 16 rowTree_16 385 pol_16_c3 = true := by decide +kernel

theorem bell_4_4 : checkChunk 16 rowTree_16 513 pol_16_c4 = true := by decide +kernel

theorem bell_4_5 : checkChunk 16 rowTree_16 641 pol_16_c5 = true := by decide +kernel

theorem bell_4_6 : checkChunk 16 rowTree_16 769 pol_16_c6 = true := by decide +kernel

theorem bell_4_7 : checkChunk 16 rowTree_16 897 pol_16_c7 = true := by decide +kernel

end QuantumComputation.Algorithms.Grover.FindAllExactVerifier
