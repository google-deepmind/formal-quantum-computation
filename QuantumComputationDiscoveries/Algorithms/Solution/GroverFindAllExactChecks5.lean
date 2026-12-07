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
# Pure-Kernel `decide +kernel` Leaf Module 5/6: Bellman chunks for `m = 256`

Zero-Mathlib parallel leaf module (`0` `sorry`, `0` `admit`, `0` `axiom`, `0` `native_decide`;
`decide +kernel` is checked by the kernel alone, no `Lean.ofReduceBool`).
-/

@[expose] public section

namespace QuantumComputation.Algorithms.Grover.FindAllExactVerifier

open QuantumComputation.Algorithms.Grover.FindAllExactRationalCert

theorem bell_8_0 : checkChunk 256 rowTree_256 1 pol_256_c0 = true := by decide +kernel

theorem bell_8_1 : checkChunk 256 rowTree_256 129 pol_256_c1 = true := by decide +kernel

theorem bell_8_2 : checkChunk 256 rowTree_256 257 pol_256_c2 = true := by decide +kernel

theorem bell_8_3 : checkChunk 256 rowTree_256 385 pol_256_c3 = true := by decide +kernel

theorem bell_8_4 : checkChunk 256 rowTree_256 513 pol_256_c4 = true := by decide +kernel

theorem bell_8_5 : checkChunk 256 rowTree_256 641 pol_256_c5 = true := by decide +kernel

theorem bell_8_6 : checkChunk 256 rowTree_256 769 pol_256_c6 = true := by decide +kernel

theorem bell_8_7 : checkChunk 256 rowTree_256 897 pol_256_c7 = true := by decide +kernel

end QuantumComputation.Algorithms.Grover.FindAllExactVerifier
