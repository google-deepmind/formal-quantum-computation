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
# Pure-Kernel `decide +kernel` Leaf Module 6/6: Bellman chunks for `m = 512, 1024`

Zero-Mathlib parallel leaf module (`0` `sorry`, `0` `admit`, `0` `axiom`, `0` `native_decide`;
`decide +kernel` is checked by the kernel alone, no `Lean.ofReduceBool`).
-/

@[expose] public section

namespace QuantumComputation.Algorithms.Grover.FindAllExactVerifier

open QuantumComputation.Algorithms.Grover.FindAllExactRationalCert

theorem bell_9_0 : checkChunk 512 rowTree_512 1 pol_512_c0 = true := by decide +kernel

theorem bell_9_1 : checkChunk 512 rowTree_512 129 pol_512_c1 = true := by decide +kernel

theorem bell_9_2 : checkChunk 512 rowTree_512 257 pol_512_c2 = true := by decide +kernel

theorem bell_9_3 : checkChunk 512 rowTree_512 385 pol_512_c3 = true := by decide +kernel

theorem bell_9_4 : checkChunk 512 rowTree_512 513 pol_512_c4 = true := by decide +kernel

theorem bell_9_5 : checkChunk 512 rowTree_512 641 pol_512_c5 = true := by decide +kernel

theorem bell_9_6 : checkChunk 512 rowTree_512 769 pol_512_c6 = true := by decide +kernel

theorem bell_9_7 : checkChunk 512 rowTree_512 897 pol_512_c7 = true := by decide +kernel

theorem bell_10_0 : checkChunk 1024 rowTree_1024 1 pol_1024_c0 = true := by decide +kernel

theorem bell_10_1 : checkChunk 1024 rowTree_1024 129 pol_1024_c1 = true := by decide +kernel

theorem bell_10_2 : checkChunk 1024 rowTree_1024 257 pol_1024_c2 = true := by decide +kernel

theorem bell_10_3 : checkChunk 1024 rowTree_1024 385 pol_1024_c3 = true := by decide +kernel

theorem bell_10_4 : checkChunk 1024 rowTree_1024 513 pol_1024_c4 = true := by decide +kernel

theorem bell_10_5 : checkChunk 1024 rowTree_1024 641 pol_1024_c5 = true := by decide +kernel

theorem bell_10_6 : checkChunk 1024 rowTree_1024 769 pol_1024_c6 = true := by decide +kernel

theorem bell_10_7 : checkChunk 1024 rowTree_1024 897 pol_1024_c7 = true := by decide +kernel

end QuantumComputation.Algorithms.Grover.FindAllExactVerifier
