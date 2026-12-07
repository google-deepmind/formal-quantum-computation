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
# Pure-Kernel `decide +kernel` Leaf Module 3/6: Bellman chunks for `m = 32, 64`

Zero-Mathlib parallel leaf module (`0` `sorry`, `0` `admit`, `0` `axiom`, `0` `native_decide`;
`decide +kernel` is checked by the kernel alone, no `Lean.ofReduceBool`).
-/

@[expose] public section

namespace QuantumComputation.Algorithms.Grover.FindAllExactVerifier

open QuantumComputation.Algorithms.Grover.FindAllExactRationalCert

theorem bell_5_0 : checkChunk 32 rowTree_32 1 pol_32_c0 = true := by decide +kernel

theorem bell_5_1 : checkChunk 32 rowTree_32 129 pol_32_c1 = true := by decide +kernel

theorem bell_5_2 : checkChunk 32 rowTree_32 257 pol_32_c2 = true := by decide +kernel

theorem bell_5_3 : checkChunk 32 rowTree_32 385 pol_32_c3 = true := by decide +kernel

theorem bell_5_4 : checkChunk 32 rowTree_32 513 pol_32_c4 = true := by decide +kernel

theorem bell_5_5 : checkChunk 32 rowTree_32 641 pol_32_c5 = true := by decide +kernel

theorem bell_5_6 : checkChunk 32 rowTree_32 769 pol_32_c6 = true := by decide +kernel

theorem bell_5_7 : checkChunk 32 rowTree_32 897 pol_32_c7 = true := by decide +kernel

theorem bell_6_0 : checkChunk 64 rowTree_64 1 pol_64_c0 = true := by decide +kernel

theorem bell_6_1 : checkChunk 64 rowTree_64 129 pol_64_c1 = true := by decide +kernel

theorem bell_6_2 : checkChunk 64 rowTree_64 257 pol_64_c2 = true := by decide +kernel

theorem bell_6_3 : checkChunk 64 rowTree_64 385 pol_64_c3 = true := by decide +kernel

theorem bell_6_4 : checkChunk 64 rowTree_64 513 pol_64_c4 = true := by decide +kernel

theorem bell_6_5 : checkChunk 64 rowTree_64 641 pol_64_c5 = true := by decide +kernel

theorem bell_6_6 : checkChunk 64 rowTree_64 769 pol_64_c6 = true := by decide +kernel

theorem bell_6_7 : checkChunk 64 rowTree_64 897 pol_64_c7 = true := by decide +kernel

end QuantumComputation.Algorithms.Grover.FindAllExactVerifier
