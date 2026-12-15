import Mathlib

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

The definitions are adapted from FormalConjectures/ErdosProblems/302.lean
at 9bc65daced6ad17f08f3fada894af359ce75c38b. The target states the affirmative
claim from the Erdős Problems index, whose negation is the conclusion of part ii.
-/

open Filter
open scoped Topology

/-- The set contains no solution with three pairwise distinct denominators. -/
def Erdos302.NoUnitFractionTriple (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ≠ b → a ≠ c → b ≠ c →
    (1 : ℚ) / a ≠ (1 : ℚ) / b + (1 : ℚ) / c

/-- The greatest achievable cardinality of a set without those solutions. -/
def Erdos302.IsMaxNoTripleCard (N m : ℕ) : Prop :=
  IsGreatest
    {k | ∃ A ⊆ Finset.Icc 1 N, Erdos302.NoUnitFractionTriple A ∧ A.card = k} m

/-- Does the ratio of the extremal cardinality to the interval size tend to one half? -/
def wishpool_target_prop : Prop :=
  ∀ f : ℕ → ℕ, (∀ N, Erdos302.IsMaxNoTripleCard N (f N)) →
    Tendsto (fun N : ℕ => (f N : ℝ) / N) atTop (𝓝 ((1 : ℝ) / 2))
