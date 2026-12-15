import Target

/-!
Cambie's construction. For an interval of length `8 * k` take the odd numbers up to `2 * k` and all
numbers from `4 * k` on. The set has more than `5 * k` elements and contains no triple, so the ratio
is at least five eighths along the multiples of eight.
-/

/-- The set with the odd numbers of the first quarter and the upper half. -/
def upperOdd (k : ℕ) : Finset ℕ :=
  (Finset.range k).image (fun i => 2 * i + 1) ∪ Finset.Icc (4 * k) (8 * k)

theorem mem_upperOdd {k x : ℕ} (hx : x ∈ upperOdd k) :
    (x % 2 = 1 ∧ x < 2 * k) ∨ (4 * k ≤ x ∧ x ≤ 8 * k) := by
  rcases Finset.mem_union.1 hx with h | h
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
    have := Finset.mem_range.1 hi
    left; omega
  · right; exact Finset.mem_Icc.1 h

theorem upperOdd_card (k : ℕ) : 5 * k ≤ (upperOdd k).card := by
  unfold upperOdd
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective, Finset.card_range, Nat.card_Icc]
  · omega
  · intro a b h
    simp only at h
    omega
  · rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    have := Finset.mem_range.1 hi
    have := Finset.mem_Icc.1 hy
    omega

theorem upperOdd_subset {k : ℕ} (hk : 1 ≤ k) : upperOdd k ⊆ Finset.Icc 1 (8 * k) := by
  intro x hx
  rw [Finset.mem_Icc]
  rcases mem_upperOdd hx with h | h <;> omega

theorem upperOdd_free {k : ℕ} (hk : 1 ≤ k) : Erdos302.NoUnitFractionTriple (upperOdd k) := by
  intro a ha b hb c hc hab hac hbc h
  have a0 : 0 < a := (Finset.mem_Icc.1 (upperOdd_subset hk ha)).1
  have b0 : 0 < b := (Finset.mem_Icc.1 (upperOdd_subset hk hb)).1
  have c0 : 0 < c := (Finset.mem_Icc.1 (upperOdd_subset hk hc)).1
  have key : b * c = a * c + a * b := by
    have a1 : (a : ℚ) ≠ 0 := by positivity
    have b1 : (b : ℚ) ≠ 0 := by positivity
    have c1 : (c : ℚ) ≠ 0 := by positivity
    field_simp at h
    have : (b * c : ℚ) = a * c + a * b := by linarith
    exact_mod_cast this
  have odd2 : ∀ x y z : ℕ, x % 2 = 1 → y % 2 = 1 → y * z = x * z + x * y → False := by
    intro x y z hx hy e
    obtain ⟨i, rfl⟩ : ∃ i, x = 2 * i + 1 := ⟨x / 2, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, y = 2 * j + 1 := ⟨y / 2, by omega⟩
    have e2 : 2 * (j * z) = 2 * (i * z) + (2 * (2 * (i * j) + i + j) + 1) := by linarith
    omega
  rcases mem_upperOdd ha with ⟨a2, a3⟩ | ⟨a2, a3⟩
  · rcases mem_upperOdd hb with ⟨b2, b3⟩ | ⟨b2, b3⟩
    · exact odd2 a b c a2 b2 key
    · rcases mem_upperOdd hc with ⟨c2, c3⟩ | ⟨c2, c3⟩
      · exact odd2 a c b a2 c2 (by linarith [Nat.mul_comm b c, Nat.mul_comm a b, Nat.mul_comm a c])
      · nlinarith [Nat.mul_le_mul b2 c2]
  · have hb3 : b ≤ 8 * k := (Finset.mem_Icc.1 (upperOdd_subset hk hb)).2
    have hc3 : c ≤ 8 * k := (Finset.mem_Icc.1 (upperOdd_subset hk hc)).2
    rcases Nat.lt_or_gt_of_ne hbc with hlt | hlt
    · nlinarith [Nat.mul_le_mul a2 hc3]
    · nlinarith [Nat.mul_le_mul a2 hb3]

/-- The maximum exists for every length. -/
theorem max_exists (N : ℕ) : ∃ m, Erdos302.IsMaxNoTripleCard N m := by
  have hb : BddAbove {k | ∃ A ⊆ Finset.Icc 1 N, Erdos302.NoUnitFractionTriple A ∧ A.card = k} := by
    refine ⟨N, ?_⟩
    rintro k ⟨A, hA, -, rfl⟩
    simpa using Finset.card_le_card hA
  refine ⟨_, Nat.sSup_mem ⟨0, ∅, by simp, ?_, rfl⟩ hb, fun k hk => le_csSup hb hk⟩
  intro a ha
  exact absurd ha (Finset.notMem_empty a)

theorem wishpool_solution : ¬ wishpool_target_prop := by
  intro H
  choose f hf using max_exists
  have h1 := (H f hf).comp (Filter.tendsto_id.const_mul_atTop' (by norm_num : 0 < 8))
  have h2 : ∀ᶠ k : ℕ in Filter.atTop, (5 / 8 : ℝ) ≤ ((fun N : ℕ => (f N : ℝ) / N) ∘ fun x => 8 * id x) k := by
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have h3 : 5 * k ≤ f (8 * k) :=
      (upperOdd_card k).trans ((hf (8 * k)).2 ⟨upperOdd k, upperOdd_subset hk, upperOdd_free hk, rfl⟩)
    have h4 : (5 * k : ℝ) ≤ f (8 * k) := by exact_mod_cast h3
    have h5 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    simp only [Function.comp_apply, id]
    rw [le_div_iff₀ (by push_cast; linarith)]
    push_cast
    linarith
  have := ge_of_tendsto h1 h2
  norm_num at this
