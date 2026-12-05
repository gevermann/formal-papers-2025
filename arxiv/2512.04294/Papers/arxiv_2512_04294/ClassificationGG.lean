module

/- Source paper attribution (adapted work): Mohsen Ben Abdallah and Marwa Ennaceur,
   "Classification of Homogeneous Odd Rota--Baxter Operators on a Modified Witt-Type Lie
   Superalgebra", arXiv:2512.04294 (https://arxiv.org/abs/2512.04294), DOI:
   10.1016/j.geomphys.2026.105833, Copyright © 2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/, legalcode:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Adapted/modified into Lean 4 formalization; no endorsement implied. -/

public import Papers.arxiv_2512_04294.StructureLemmas

/-!
# Classification of the `(GG)` Functional Equation on `ModifiedWitt`

This module classifies all solutions `g : ℤ → K` to the `(GG)` functional equation `IsGG k g`
over any field `K` of characteristic zero, establishes converse constructors for every solution
family (zero, shifted delta, `δ₀`, odd two-point, and periodic rational), and constructs explicit
counterexamples over `ℂ` refuting the source paper's parity restriction (`k` odd) and
full-support rational formula in the infinite-support branch.

## Main declarations

- `Papers.arxiv_2512_04294.ModifiedWitt.isGG_deltaShift`,
  `Papers.arxiv_2512_04294.ModifiedWitt.isGG_deltaZero_const`,
  `Papers.arxiv_2512_04294.ModifiedWitt.odd_iff_exists_two_mul_eq_one_sub`,
  `Papers.arxiv_2512_04294.ModifiedWitt.div_two_eq_of_two_mul_eq_one_sub`,
  `Papers.arxiv_2512_04294.ModifiedWitt.isGG_oddTwoPoint`,
  `Papers.arxiv_2512_04294.ModifiedWitt.isGG_periodicRational`: converse constructors for
  solutions `g` of `(GG)`.
- `Papers.arxiv_2512_04294.ModifiedWitt.isGG_iff_cases`: complete classification of `IsGG k g`
  over a characteristic-zero field `K` into the zero, shifted-delta, `δ₀`, odd two-point, and
  periodic rational branches.
- `Papers.arxiv_2512_04294.ModifiedWitt.thm_main_even_infinite_counterexample`,
  `Papers.arxiv_2512_04294.ModifiedWitt.thm_main_fullSupportFormula_counterexample`: refutations
  over `ℂ` of the parity restriction (`k` odd) and the full-support rational formula at `k = 3`.

## Source correspondence

- `main.tex` (arXiv:2512.04294):
  - Section 2.4: `isGG_deltaShift`, `isGG_deltaZero_const`,
    `isGG_oddTwoPoint`, `isGG_periodicRational`, `isGG_iff_cases`,
    `thm_main_even_infinite_counterexample`, and `thm_main_fullSupportFormula_counterexample`.

## Formalization Notes

- Section 2.4: omits even `k` in both the `δ₀` and infinite-support branches
  (`thm_main_even_infinite_counterexample` gives `k = 2`, `d = 2`); and in the infinite-support
  branch claims `supp(g) = ℤ \ {1 - k}` with rational formula `((k - 1) c) / (m + k - 1)` off
  `1 - k`, which fails `(GG)` when `m + n = 1 - k` (`thm_main_fullSupportFormula_counterexample`
  fails at `(2, -2)` for `k = 3`), whereas the exact support is a proper subgroup `(d : ℤ) ∣ m`
  with `2 ≤ d` and `¬ ((d : ℤ) ∣ 1 - k)`.
-/

public section

namespace Papers.arxiv_2512_04294

namespace ModifiedWitt

section ClassificationGG

/-- For every `k : ℤ` and `c : R`, the shifted delta function `m ↦ if m = 1 - k then c else 0`
satisfies the `(GG)` functional equation `IsGG k`. -/
theorem isGG_deltaShift {R : Type*} [CommRing R] (k : ℤ) (c : R) :
    IsGG k (fun m : ℤ ↦ if m = 1 - k then c else 0) := by
  intro m n
  by_cases hm : m = 1 - k <;> by_cases hn : n = 1 - k
  · subst hm hn
    by_cases hk : k = 1
    · subst hk
      simp
    · have hmn : 1 - k + (1 - k) ≠ 1 - k := by omega
      simp [hmn]
  · subst hm
    by_cases hmn : 1 - k + n = 1 - k
    · have hn0 : n = 0 := by omega
      subst hn0
      simp [hn]
    · simp [hn, hmn]
  · subst hn
    by_cases hmn : m + (1 - k) = 1 - k
    · have hm0 : m = 0 := by omega
      subst hm0
      simp [hm]
    · simp [hm, hmn]
  · by_cases hmn : m + n = 1 - k
    · simp [hm, hn, hmn]
    · simp [hm, hn, hmn]

/-- For every `k : ℤ` and `c : R`, the delta function `m ↦ if m = 0 then c else 0` satisfies
the `(GG)` functional equation `IsGG k`. -/
theorem isGG_deltaZero_const {R : Type*} [CommRing R] (k : ℤ) (c : R) :
    IsGG k (fun m : ℤ ↦ if m = 0 then c else 0) := by
  intro m n
  by_cases hm : m = 0 <;> by_cases hn : n = 0
  · subst hm hn
    simp only [sub_self, Int.cast_zero, zero_mul, ite_true, add_zero, zero_add]
    push_cast
    ring
  · subst hm
    simp [hn]
  · subst hn
    simp [hm]
  · by_cases hmn : m + n = 0
    · have heq : n = -m := eq_neg_of_add_eq_zero_right hmn
      subst heq
      simp [hm]
    · simp [hm, hn, hmn]

/-- An integer `k` is odd if and only if `1 - k` is even (`∃ p : ℤ, 2 * p = 1 - k`). -/
theorem odd_iff_exists_two_mul_eq_one_sub {k : ℤ} : Odd k ↔ ∃ p : ℤ, 2 * p = 1 - k := by
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨-a, by omega⟩, fun ⟨p, hp⟩ ↦ ⟨-p, by omega⟩⟩

/-- Whenever `2 * p = 1 - k`, integer Euclidean division `(1 - k) / 2` equals `p`. -/
theorem div_two_eq_of_two_mul_eq_one_sub {k p : ℤ} (hp : 2 * p = 1 - k) : (1 - k) / 2 = p := by
  omega

/-- For any `k, p : ℤ` with `2 * p = 1 - k` and any `c : R`, the two-point sequence
`m ↦ if m = 0 then c else if m = p then 2 * c else 0` satisfies `IsGG k`. -/
theorem isGG_oddTwoPoint {R : Type*} [CommRing R] {k p : ℤ} (hp : 2 * p = 1 - k) (c : R) :
    IsGG k (fun m : ℤ ↦ if m = 0 then c else if m = p then 2 * c else 0) := by
  intro m n
  by_cases hp0 : p = 0
  · subst hp0
    have hfn : (fun m : ℤ ↦ if m = 0 then c else if m = 0 then 2 * c else 0) =
        fun m : ℤ ↦ if m = 0 then c else 0 := by
      ext x
      split_ifs <;> rfl
    rw [hfn]
    exact isGG_deltaZero_const k c m n
  · by_cases hm0 : m = 0 <;> by_cases hn0 : n = 0
    · subst m n
      simp only [sub_self, Int.cast_zero, zero_mul, ite_true, add_zero, zero_add]
      push_cast
      ring
    · subst m
      by_cases hnp : n = p
      · subst n
        simp [hp0, show -p + k - 1 = -3 * p by omega, show -p - k + 1 = p by omega]
        ring
      · simp [hn0, hnp]
    · subst n
      by_cases hmp : m = p
      · subst m
        simp only [sub_zero, ite_true, add_zero, hp0, ite_false]
        rw [show p + k - 1 = -p by omega, show p - k + 1 = 3 * p by omega]
        push_cast
        ring
      · simp [hm0, hmp]
    · by_cases hmp : m = p <;> by_cases hnp : n = p
      · subst m n
        have h2p0 : p + p ≠ 0 := by omega
        have h2pp : p + p ≠ p := by omega
        simp [h2p0, h2pp]
      · subst m
        by_cases hmn0 : p + n = 0
        · have hneg : n = -p := by omega
          subst n
          have hne : -p ≠ p := by omega
          have hkR : (k : R) = 1 - 2 * (p : R) := by
            have hkZ := congrArg (Int.cast : ℤ → R) (by omega : k = 1 - 2 * p)
            simpa using hkZ
          simp [hp0, hne, hkR]
          ring
        · have hmnp : p + n ≠ p := by omega
          simp [hp0, hn0, hnp, hmn0, hmnp]
      · subst n
        by_cases hmn0 : m + p = 0
        · have hneg : m = -p := by omega
          subst m
          have hne : -p ≠ p := by omega
          have hkR : (k : R) = 1 - 2 * (p : R) := by
            have hkZ := congrArg (Int.cast : ℤ → R) (by omega : k = 1 - 2 * p)
            simpa using hkZ
          simp [hp0, hne, hkR]
          ring
        · have hmnp : m + p ≠ p := by omega
          simp [hp0, hm0, hmp, hmn0, hmnp]
      · by_cases hmn0 : m + n = 0
        · simp [hm0, hn0, hmp, hnp, hmn0]
        · by_cases hmnp : m + n = p <;> simp [hm0, hn0, hmp, hnp, hmn0, hmnp]

/-- For any `k : ℤ`, `d : ℕ` with `¬ ((d : ℤ) ∣ 1 - k)`, and `c : K` over a characteristic-zero
field `K`, the periodic rational sequence supported on `(d : ℤ) ∣ m` satisfies `IsGG k`. -/
theorem isGG_periodicRational {K : Type*} [Field K] [CharZero K] {k : ℤ} {d : ℕ}
    (hd : ¬ ((d : ℤ) ∣ 1 - k)) (c : K) :
    IsGG k (fun m : ℤ ↦
      if (d : ℤ) ∣ m then ((k - 1 : ℤ) : K) * c / ((m + k - 1 : ℤ) : K) else 0) := by
  have hne : ∀ m : ℤ, (d : ℤ) ∣ m → ((m + k - 1 : ℤ) : K) ≠ 0 := by
    intro m hm
    refine Int.cast_ne_zero.mpr fun h0 ↦ hd ?_
    rwa [show 1 - k = m by omega]
  intro m n
  by_cases hm : (d : ℤ) ∣ m <;> by_cases hn : (d : ℤ) ∣ n
  · have hmn : (d : ℤ) ∣ m + n := dvd_add hm hn
    have hum : ((m + k - 1 : ℤ) : K) ≠ 0 := hne m hm
    have hun : ((n + k - 1 : ℤ) : K) ≠ 0 := hne n hn
    have huw : ((m + n + k - 1 : ℤ) : K) ≠ 0 := hne (m + n) hmn
    simp only [hm, hn, hmn, ite_true]
    field_simp
    push_cast
    ring
  · have hmn : ¬ ((d : ℤ) ∣ m + n) := fun h ↦ hn ((Int.dvd_add_right hm).mp h)
    simp [hm, hn, hmn]
  · have hmn : ¬ ((d : ℤ) ∣ m + n) := fun h ↦ hm ((Int.dvd_add_left hn).mp h)
    simp [hm, hn, hmn]
  · simp [hm, hn]

private lemma int_subset_dvd_of_add_neg {J : ℤ → Prop} (h0 : J 0)
    (hneg : ∀ m : ℤ, J m → J (-m)) (hadd : ∀ m n : ℤ, J m → J n → J (m + n)) :
    ∃ d : ℕ, ∀ m : ℤ, J m ↔ (d : ℤ) ∣ m := by
  have hint : ∀ {a : ℤ}, J a → ∀ q : ℤ, J (a * q) := by
    intro a ha q
    have hnat : ∀ n : ℕ, J (a * (n : ℤ)) := by
      intro n
      induction n with
      | zero => simpa using h0
      | succ n ih =>
        rw [Nat.cast_succ, mul_add, mul_one]
        exact hadd _ _ ih ha
    cases q with
    | ofNat n => exact hnat n
    | negSucc n =>
      rw [Int.negSucc_eq, mul_neg]
      exact hneg _ (hnat (n + 1))
  by_cases hall : ∀ m : ℤ, J m → m = 0
  · refine ⟨0, fun m ↦ ⟨fun hm ↦ by simp [hall m hm], fun hm ↦ ?_⟩⟩
    obtain ⟨q, rfl⟩ := hm
    simpa using h0
  · push Not at hall
    obtain ⟨m₀, hm₀, hm₀0⟩ := hall
    have hex : ∃ n : ℕ, 0 < n ∧ J (n : ℤ) := by
      refine ⟨m₀.natAbs, Int.natAbs_pos.mpr hm₀0, ?_⟩
      rcases Int.natAbs_eq m₀ with hpos | hneg_eq
      · rw [← hpos]; exact hm₀
      · have h1 : (m₀.natAbs : ℤ) = -m₀ := by omega
        rw [h1]; exact hneg _ hm₀
    classical
    let d : ℕ := Nat.find hex
    have hd_pos : 0 < d := (Nat.find_spec hex).1
    have hd_mem : J (d : ℤ) := (Nat.find_spec hex).2
    refine ⟨d, fun m ↦ ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩⟩
    · have hrem_mem : J (m % d) := by
        have hq : J (-((d : ℤ) * (m / d))) := hneg _ (hint hd_mem (m / d))
        rw [Int.emod_def, sub_eq_add_neg]
        exact hadd _ _ hm hq
      have hd_zpos : (0 : ℤ) < d := Int.natCast_pos.mpr hd_pos
      have hrem_nn : 0 ≤ m % d := Int.emod_nonneg m (ne_of_gt hd_zpos)
      have hrem_lt : m % d < d := Int.emod_lt_of_pos m hd_zpos
      let r : ℕ := (m % d).toNat
      have hr_cast : (r : ℤ) = m % d := Int.toNat_of_nonneg hrem_nn
      have hr_lt : r < d := by omega
      have hr_zero : r = 0 := by
        by_contra hr_pos
        exact Nat.find_min hex hr_lt ⟨Nat.pos_of_ne_zero hr_pos, hr_cast ▸ hrem_mem⟩
      have hrem0 : m % d = 0 := by omega
      exact Int.dvd_of_emod_eq_zero hrem0
    · obtain ⟨q, rfl⟩ := hm
      exact hint hd_mem q

/-- Complete classification of solutions `g : ℤ → K` to `IsGG k g` over a characteristic-zero
field `K`. -/
theorem isGG_iff_cases {K : Type*} [Field K] [CharZero K] {k : ℤ} {g : ℤ → K} :
    IsGG k g ↔
      (g = 0) ∨
      (∃ c : K, c ≠ 0 ∧ ∀ m : ℤ, g m = if m = 1 - k then c else 0) ∨
      (k ≠ 1 ∧ ∃ c : K, c ≠ 0 ∧ ∀ m : ℤ, g m = if m = 0 then c else 0) ∨
      (k ≠ 1 ∧ Odd k ∧ ∃ c : K, c ≠ 0 ∧ ∃ p : ℤ, 2 * p = 1 - k ∧
        ∀ m : ℤ, g m = if m = 0 then c else if m = p then 2 * c else 0) ∨
      (k ≠ 1 ∧ ∃ c : K, c ≠ 0 ∧ ∃ d : ℕ, 2 ≤ d ∧ ¬ ((d : ℤ) ∣ 1 - k) ∧
        ∀ m : ℤ, g m =
          if (d : ℤ) ∣ m then ((k - 1 : ℤ) : K) * c / ((m + k - 1 : ℤ) : K) else 0) := by
  constructor
  · intro hg
    by_cases hall : ∀ m : ℤ, g m = 0
    · exact Or.inl (funext hall)
    push Not at hall
    by_cases h0 : g 0 = 0
    · exact Or.inr (Or.inl (lem_gStructure_partOne hg h0 hall))
    by_cases hk : k = 1
    · subst hk
      refine Or.inr (Or.inl ⟨g 0, h0, fun m ↦ ?_⟩)
      split_ifs with hm
      · rw [hm]
        rfl
      · by_contra hgm
        have hfund := eq_fundamental hg hgm
        rw [show m + 1 - 1 = m by omega, show (1 - 1 : ℤ) = 0 by rfl, Int.cast_zero,
          zero_mul] at hfund
        rcases mul_eq_zero.mp hfund with hcast | hg0
        · exact hm (by have := Int.cast_eq_zero.mp hcast; omega)
        · exact hgm hg0
    have h1k : g (1 - k) = 0 := lem_gStructure_partTwo_repaired hg h0 hk
    by_cases htwo : ∃ p : ℤ, 2 * p = 1 - k ∧ g p ≠ 0
    · obtain ⟨p, hp, hgp⟩ := htwo
      have hp0 : p ≠ 0 := by omega
      have hk_odd : Odd k := odd_iff_exists_two_mul_eq_one_sub.mpr ⟨p, hp⟩
      have hgp_val : g p = 2 * g 0 := by
        have hfund := eq_fundamental hg hgp
        rw [show p + k - 1 = -p by omega, show k - 1 = -2 * p by omega] at hfund
        push_cast at hfund
        have hpK : (p : K) ≠ 0 := Int.cast_ne_zero.mpr hp0
        have hmul : (p : K) * g p = (p : K) * (2 * g 0) := by
          calc (p : K) * g p
              = -(-((p : K)) * g p) := by ring
            _ = -(-2 * (p : K) * g 0) := by rw [hfund]
            _ = (p : K) * (2 * g 0) := by ring
        exact mul_left_cancel₀ hpK hmul
      have hneg_p : g (-p) = 0 :=
        eq_zero_of_two_mul_eq_sub_one hg h0 hk (by omega : 2 * (-p) = k - 1)
      have hneg_2p : g (-2 * p) = 0 := by
        by_contra hne
        have hhalf : 2 * (-2 * p) + k - 1 ≠ 0 := by omega
        have hsym := (lem_symmetry_repaired hg h0 hk hne hhalf).1
        rw [show -(-2 * p) = 1 - k by omega] at hsym
        exact hsym h1k
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hk, hk_odd, g 0, h0, p, hp, fun m ↦ ?_⟩)))
      split_ifs with hm0 hmp
      · rw [hm0]
      · rw [hmp, hgp_val]
      · by_contra hgm
        have hm_negp : m ≠ -p := fun h ↦ hgm (h ▸ hneg_p)
        have hm_neg2p : m ≠ -2 * p := fun h ↦ hgm (h ▸ hneg_2p)
        have hmnk : m ≠ p + k - 1 := by omega
        have hmp_ne : g (m + p) ≠ 0 := fun hmp0 ↦
          hgm ((lem_propagation hg hgp hmp hmnk).mpr hmp0)
        have hprop2 := lem_propagation hg hmp_ne (by omega : -p ≠ m + p)
          (by omega : -p ≠ m + p + k - 1)
        rw [show -p + (m + p) = m by omega] at hprop2
        exact hgm (hprop2.mp hneg_p)
    · push Not at htwo
      have hJ_neg : ∀ {m : ℤ}, g m ≠ 0 → g (-m) ≠ 0 := by
        intro m hm
        have hhalf : 2 * m + k - 1 ≠ 0 := fun heq ↦ hm (htwo m (by omega))
        exact (lem_symmetry_repaired hg h0 hk hm hhalf).1
      have hJ_add : ∀ {m n : ℤ}, g m ≠ 0 → g n ≠ 0 → g (m + n) ≠ 0 := by
        intro m n hm hn
        by_cases hmn : m = n
        · subst hmn
          by_cases hm0 : m = 0
          · subst hm0; simpa using h0
          · by_cases h3m : 3 * m = k - 1
            · have hprop := lem_propagation hg hm (by omega : -2 * m ≠ m)
                (by omega : -2 * m ≠ m + k - 1)
              have hneg2m_ne : g (-2 * m) ≠ 0 := by
                intro hneg2m0
                have hnegm0 : g (-m) = 0 := by
                  have h1 := hprop.mp hneg2m0
                  rwa [show -2 * m + m = -m by omega] at h1
                exact hJ_neg hn hnegm0
              have h2m_ne := hJ_neg hneg2m_ne
              rwa [show -(-2 * m) = m + m by omega] at h2m_ne
            · have hprop := lem_propagation hg (hJ_neg hm) (by omega : 2 * m ≠ -m)
                (by omega : 2 * m ≠ -m + k - 1)
              rw [show 2 * m + -m = m by omega] at hprop
              intro h2m0
              exact hm (hprop.mp (by rwa [show m + m = 2 * m by omega] at h2m0))
        · by_cases hmnk : m = n + k - 1
          · have hprop := lem_propagation hg (hJ_neg hn) (by omega : -m ≠ -n)
              (by omega : -m ≠ -n + k - 1)
            intro hsum0
            have hneg_sum0 : g (-m + -n) = 0 := by
              rw [show -m + -n = -(m + n) by omega]
              by_contra hne
              have h2 := hJ_neg hne
              rw [neg_neg] at h2
              exact h2 hsum0
            exact hJ_neg hm (hprop.mpr hneg_sum0)
          · exact fun hsum0 ↦ hm ((lem_propagation hg hn hmn hmnk).mpr hsum0)
      obtain ⟨d, hd⟩ := int_subset_dvd_of_add_neg (J := fun m : ℤ ↦ g m ≠ 0) h0
        (fun _ hm ↦ hJ_neg hm) (fun _ _ hm hn ↦ hJ_add hm hn)
      have hd_ne_one : d ≠ 1 := by
        intro hd1
        have h1k_mem : g (1 - k) ≠ 0 := (hd (1 - k)).mpr (by rw [hd1]; exact one_dvd _)
        exact h1k_mem h1k
      rcases Nat.eq_zero_or_pos d with rfl | hd_pos
      · refine Or.inr (Or.inr (Or.inl ⟨hk, g 0, h0, fun m ↦ ?_⟩))
        split_ifs with hm0
        · rw [hm0]
        · by_contra hgm
          have hdiv : (0 : ℤ) ∣ m := (hd m).mp hgm
          exact hm0 (zero_dvd_iff.mp hdiv)
      · have hd2 : 2 ≤ d := by omega
        have hd_ndvd : ¬ ((d : ℤ) ∣ 1 - k) := by
          intro hdiv
          exact ((hd (1 - k)).mpr hdiv) h1k
        refine Or.inr (Or.inr (Or.inr (Or.inr ⟨hk, g 0, h0, d, hd2, hd_ndvd, fun m ↦ ?_⟩)))
        split_ifs with hdm
        · have hgm : g m ≠ 0 := (hd m).mpr hdm
          have hfund := eq_fundamental hg hgm
          have hm_ne : m + k - 1 ≠ 0 := fun heq ↦ hd_ndvd (by rwa [show 1 - k = m by omega])
          have hmK : ((m + k - 1 : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr hm_ne
          exact eq_div_of_mul_eq hmK (by rw [mul_comm, hfund])
        · by_contra hgm
          exact hdm ((hd m).mp hgm)
  · rintro (rfl | ⟨c, _, hg⟩ | ⟨_, c, _, hg⟩ | ⟨_, _, c, _, p, hp, hg⟩ |
      ⟨_, c, _, d, _, hd_ndvd, hg⟩)
    · intro m n; simp
    · rw [show g = fun m : ℤ ↦ if m = 1 - k then c else 0 from funext hg]
      exact isGG_deltaShift k c
    · rw [show g = fun m : ℤ ↦ if m = 0 then c else 0 from funext hg]
      exact isGG_deltaZero_const k c
    · rw [show g = fun m : ℤ ↦ if m = 0 then c else if m = p then 2 * c else 0 from funext hg]
      exact isGG_oddTwoPoint hp c
    · rw [show g = fun m : ℤ ↦
        if (d : ℤ) ∣ m then ((k - 1 : ℤ) : K) * c / ((m + k - 1 : ℤ) : K) else 0 from funext hg]
      exact isGG_periodicRational hd_ndvd c

/-- Counterexample at `k = 2` (`Even 2 ∧ 2 ≠ 1`) refuting the claim that infinite-support
solutions of `(GG)` only occur for odd `k`: the `d = 2` periodic rational function yields a
genuine weight-zero Rota--Baxter operator on `ModifiedWitt ℂ` with `g 0 ≠ 0` and infinite
support. -/
theorem thm_main_even_infinite_counterexample :
    let g : ℤ → ℂ := fun m ↦ if (2 : ℤ) ∣ m then 1 / ((m + 1 : ℤ) : ℂ) else 0
    Even (2 : ℤ) ∧ (2 : ℤ) ≠ 1 ∧ g 0 ≠ 0 ∧ Set.Infinite {m : ℤ | g m ≠ 0} ∧
      IsWeightZeroRotaBaxter (oddOp (R := ℂ) 2 0 g) := by
  dsimp only
  refine ⟨⟨1, rfl⟩, by decide, ?_, ?_, ?_⟩
  · simp
  · refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ (2 * n : ℤ))
      (fun a b h ↦ by simp at h; omega) fun n ↦ ?_
    have hdiv : (2 : ℤ) ∣ (2 * (n : ℤ)) := ⟨n, rfl⟩
    simp only [Set.mem_ofPred_eq, hdiv, ite_true, ne_eq, one_div, inv_eq_zero]
    exact Int.cast_ne_zero.mpr (by omega)
  · rw [isWeightZeroRotaBaxter_oddOp_iff]
    refine ⟨fun _ _ ↦ by simp, ?_, fun _ _ ↦ by simp⟩
    have hgg := isGG_periodicRational (K := ℂ) (k := 2) (d := 2) (by decide) 1
    have hfn : (fun m : ℤ ↦ if (2 : ℤ) ∣ m then ((2 - 1 : ℤ) : ℂ) * 1 / ((m + 2 - 1 : ℤ) : ℂ)
        else 0) = fun m : ℤ ↦ if (2 : ℤ) ∣ m then 1 / ((m + 1 : ℤ) : ℂ) else 0 := by
      ext m
      split_ifs
      · simp [show m + 2 - 1 = m + 1 by omega]
      · rfl
    rwa [← hfn]

/-- Counterexample at `k = 3` refuting the full-support formula
`g(m) = ((k - 1) c) / (m + k - 1)` for `m ≠ 1 - k`: it fails `IsGG 3` at `(2, -2)` and fails
`IsWeightZeroRotaBaxter`. -/
theorem thm_main_fullSupportFormula_counterexample :
    let gBad : ℤ → ℂ := fun m ↦ if m = -2 then 0 else (2 : ℂ) / ((m + 2 : ℤ) : ℂ)
    ¬ IsGG 3 gBad ∧ ¬ IsWeightZeroRotaBaxter (oddOp (R := ℂ) 3 0 gBad) := by
  dsimp only
  have hnotGG : ¬ IsGG 3 (fun m : ℤ ↦ if m = -2 then (0 : ℂ) else 2 / ((m + 2 : ℤ) : ℂ)) := by
    intro hgg
    have hval := hgg 2 (-2)
    norm_num at hval
  refine ⟨hnotGG, fun hRB ↦ hnotGG ((isWeightZeroRotaBaxter_oddOp_iff.mp hRB).2.1)⟩

end ClassificationGG

end ModifiedWitt

end Papers.arxiv_2512_04294
