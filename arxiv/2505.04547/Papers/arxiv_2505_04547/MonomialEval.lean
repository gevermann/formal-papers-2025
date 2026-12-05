module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Armstrong-Goodall, Yvain Bruned,
   "Birkhoff normal form via decorated trees", arXiv:2505.04547 (arXiv:2505.04547v1),
   https://arxiv.org/abs/2505.04547. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_04547.MainTheorem

/-!
# Concrete `d = 1` Fourier Monomial Evaluators for Cubic NLS Normal Form Computations

Provides `mon1` Fourier monomial constructors on `ℤ` (`d = 1`) together with rational evaluators
(`evalH0Q`, `evalH1Q`, `evalH1ResQ`, `evalH1NrQ`, `evalF1Q`, `evalBracketQ`, `evalF2Q`,
`evalC3Q`, `evalC4Q`, `evalF3Q`, and iterated bracket kernels) proved exact against
`MvPowerSeries.coeff` for `nlsH0 1`, `nlsH1 1`, `bnfGenerator 1 0 i`, and `fourierPoissonBracket`,
under standard Lean axioms.

## Main declarations

* `finOne`, `mon1`, `sortInt`, `canonSplitsOfDeg`, `listPhase1`: `d = 1` integer-frequency
  monomials, canonical antidiagonal splittings, and dispersion phases.
* `evalH0Q`, `evalH1Q`, `evalH1ResQ`, `evalH1NrQ`, `evalF1Q`, `evalBracketQ`, `evalF2Q`,
  `evalC3Q`, `evalC4Q`, `evalF3Q`, `evalH1F1Q`, `evalH0F1_F1Q`, `evalH1F1_F1Q`,
  `evalH0F1_F1_F1Q`, `evalH1ResF2Q`, `evalH0F1_F2Q`, `evalF2HalfQ`, `evalH1ResF2HalfQ`,
  `evalH0F1_F2HalfQ`: `ℚ`-valued Fourier monomial evaluators and `_def` APIs.
* `coeff_nlsH0_mon1`, `evalH1Q_eq_coeff`, `evalH1ResQ_eq_coeff`, `evalH1NrQ_eq_coeff`,
  `evalF1Q_eq_coeff`, `evalBracketQ_imag_real`, `evalF2Q_eq_coeff`, `evalF3Q_eq_coeff`,
  `evalH0F1Q_eq_neg_evalH1NrQ`, and sort-invariance lemmas.
-/

public section

namespace Papers.arxiv_2505_04547

open scoped BigOperators

/-! ### Part 1: `d = 1` Monomial Embedding and Dispersion Phase -/

/-- Embeds an integer frequency `k : ℤ` into `Freq 1`. -/
noncomputable def finOne (k : ℤ) : Freq 1 := fun _ ↦ k

@[simp] theorem finOne_apply (k : ℤ) (j : Fin 1) : finOne k j = k := by rfl

private lemma finOne_injective : Function.Injective finOne := fun _ _ h ↦ congrFun h 0

@[simp] theorem freqNormSq_finOne (k : ℤ) : freqNormSq (finOne k) = k ^ 2 := by
  rw [freqNormSq_def, Fin.sum_univ_one]; rfl

/-- Builds the `d = 1` Fourier monomial `∏_{k ∈ a} u_k · ∏_{k ∈ b} ū_k`. -/
noncomputable def mon1 (a b : List ℤ) : FourierVar 1 →₀ ℕ :=
  (a.map fun k ↦ Finsupp.single (.inl (finOne k)) 1).sum +
    (b.map fun k ↦ Finsupp.single (.inr (finOne k)) 1).sum

private lemma list_sum_finsupp_apply (l : List (FourierVar 1 →₀ ℕ)) (v : FourierVar 1) :
    l.sum v = (l.map fun f ↦ f v).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

@[simp] theorem mon1_apply_inl (a b : List ℤ) (k : ℤ) :
    mon1 a b (.inl (finOne k)) = a.count k := by
  simp only [mon1, Finsupp.add_apply, list_sum_finsupp_apply, List.map_map]
  have h1 : (a.map ((fun f : FourierVar 1 →₀ ℕ ↦ f (.inl (finOne k))) ∘
      fun k' ↦ Finsupp.single (.inl (finOne k')) 1)).sum = a.count k := by
    induction a with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, Function.comp_apply, Finsupp.single_apply, Sum.inl.injEq,
        List.sum_cons, List.count_cons, finOne_injective.eq_iff, beq_iff_eq]
      split_ifs with h; · simp [ih]; omega
      · simp [ih]
  have h2 : (b.map ((fun f : FourierVar 1 →₀ ℕ ↦ f (.inl (finOne k))) ∘
      fun k' ↦ Finsupp.single (.inr (finOne k')) 1)).sum = 0 := by
    induction b with | nil => simp | cons _ _ ih => simp [ih]
  rw [h1, h2, add_zero]

@[simp] theorem mon1_apply_inr (a b : List ℤ) (k : ℤ) :
    mon1 a b (.inr (finOne k)) = b.count k := by
  simp only [mon1, Finsupp.add_apply, list_sum_finsupp_apply, List.map_map]
  have h1 : (a.map ((fun f : FourierVar 1 →₀ ℕ ↦ f (.inr (finOne k))) ∘
      fun k' ↦ Finsupp.single (.inl (finOne k')) 1)).sum = 0 := by
    induction a with | nil => simp | cons _ _ ih => simp [ih]
  have h2 : (b.map ((fun f : FourierVar 1 →₀ ℕ ↦ f (.inr (finOne k))) ∘
      fun k' ↦ Finsupp.single (.inr (finOne k')) 1)).sum = b.count k := by
    induction b with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, Function.comp_apply, Finsupp.single_apply, Sum.inr.injEq,
        List.sum_cons, List.count_cons, finOne_injective.eq_iff, beq_iff_eq]
      split_ifs with h; · simp [ih]; omega
      · simp [ih]
  rw [h1, h2, zero_add]

private lemma mon1_apply_inl_fin (a b : List ℤ) (k : Freq 1) :
    mon1 a b (.inl k) = a.count (k 0) := by
  have hk : k = finOne (k 0) := by ext i; fin_cases i; rfl
  calc mon1 a b (.inl k) = mon1 a b (.inl (finOne (k 0))) := by rw [← hk]
    _ = a.count (k 0) := mon1_apply_inl a b (k 0)

private lemma mon1_apply_inr_fin (a b : List ℤ) (k : Freq 1) :
    mon1 a b (.inr k) = b.count (k 0) := by
  have hk : k = finOne (k 0) := by ext i; fin_cases i; rfl
  calc mon1 a b (.inr k) = mon1 a b (.inr (finOne (k 0))) := by rw [← hk]
    _ = b.count (k 0) := mon1_apply_inr a b (k 0)

@[simp] theorem mon1_add_single_inl (a b : List ℤ) (k : ℤ) :
    mon1 a b + Finsupp.single (.inl (finOne k)) 1 = mon1 (k :: a) b := by
  have ha : (mon1 (k :: a) b : FourierVar 1 →₀ ℕ) =
      mon1 a b + Finsupp.single (.inl (finOne k)) 1 := by
    ext v; cases v with
    | inl f =>
      have hf : f = finOne (f 0) := by ext i; fin_cases i; rfl
      rw [hf, Finsupp.add_apply, mon1_apply_inl, mon1_apply_inl, Finsupp.single_apply,
        List.count_cons]
      by_cases hkf : k = f 0
      · subst hkf; simp
      · have hne : Sum.inl (finOne k) ≠ (Sum.inl (finOne (f 0)) : FourierVar 1) := by
          simpa [Sum.inl.injEq, finOne_injective.eq_iff] using hkf
        simp [hkf, hne]
    | inr f => simp [mon1_apply_inr_fin]
  exact ha.symm

@[simp] theorem mon1_add_single_inr (a b : List ℤ) (k : ℤ) :
    mon1 a b + Finsupp.single (.inr (finOne k)) 1 = mon1 a (k :: b) := by
  have hb : (mon1 a (k :: b) : FourierVar 1 →₀ ℕ) =
      mon1 a b + Finsupp.single (.inr (finOne k)) 1 := by
    ext v; cases v with
    | inl f => simp [mon1_apply_inl_fin]
    | inr f =>
      have hf : f = finOne (f 0) := by ext i; fin_cases i; rfl
      rw [hf, Finsupp.add_apply, mon1_apply_inr, mon1_apply_inr, Finsupp.single_apply,
        List.count_cons]
      by_cases hkf : k = f 0
      · subst hkf; simp
      · have hne : Sum.inr (finOne k) ≠ (Sum.inr (finOne (f 0)) : FourierVar 1) := by
          simpa [Sum.inr.injEq, finOne_injective.eq_iff] using hkf
        simp [hkf, hne]
  exact hb.symm

@[simp] theorem monomialDeg_mon1 (a b : List ℤ) :
    monomialDeg (mon1 a b) = a.length + b.length := by
  have ha : ∀ l : List ℤ,
      monomialDeg ((l.map fun k ↦ Finsupp.single (.inl (finOne k)) 1).sum) = l.length := by
    intro l; induction l with | nil => simp | cons _ _ ih => simp [ih]; omega
  have hb : ∀ l : List ℤ,
      monomialDeg ((l.map fun k ↦ Finsupp.single (.inr (finOne k)) 1).sum) = l.length := by
    intro l; induction l with | nil => simp | cons _ _ ih => simp [ih]; omega
  rw [mon1, map_add, ha, hb]

@[simp] theorem netMomentum_mon1 (a b : List ℤ) :
    netMomentum (mon1 a b) = finOne (a.sum - b.sum) := by
  have ha : ∀ l : List ℤ,
      netMomentum ((l.map fun k ↦ Finsupp.single (.inl (finOne k)) 1).sum) = finOne l.sum := by
    intro l; induction l with
    | nil => ext i; simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, map_add, netMomentum_single_inl, Nat.cast_one,
        one_smul, ih]; ext i; simp
  have hb : ∀ l : List ℤ,
      netMomentum ((l.map fun k ↦ Finsupp.single (.inr (finOne k)) 1).sum) = finOne (-l.sum) := by
    intro l; induction l with
    | nil => ext i; simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, map_add, netMomentum_single_inr, Nat.cast_one,
        one_smul, ih]; ext i; simp; omega
  rw [mon1, map_add, ha, hb]; ext i; simp; omega

@[simp] theorem monomialPhase_mon1 (a b : List ℤ) :
    monomialPhase (mon1 a b) = (a.map (· ^ 2)).sum - (b.map (· ^ 2)).sum := by
  have ha : ∀ l : List ℤ,
      monomialPhase ((l.map fun k ↦ Finsupp.single (.inl (finOne k)) 1).sum) =
        (l.map (· ^ 2)).sum := by
    intro l; induction l with | nil => simp | cons _ _ ih => simp [ih]
  have hb : ∀ l : List ℤ,
      monomialPhase ((l.map fun k ↦ Finsupp.single (.inr (finOne k)) 1).sum) =
        -((l.map (· ^ 2)).sum) := by
    intro l; induction l with | nil => simp | cons _ _ ih => simp [ih]; ring
  rw [mon1, map_add, ha, hb]; ring

private lemma quarticMonomial_eq_single (k₁ k₂ k₃ k₄ : Freq 1) :
    quarticMonomial (d := 1) ![k₁, k₂, k₃, k₄] =
      Finsupp.single (.inl k₁) 1 + Finsupp.single (.inr k₂) 1 +
        Finsupp.single (.inl k₃) 1 + Finsupp.single (.inr k₄) 1 := by
  let q : FourierVar 1 →₀ ℕ :=
    Finsupp.single (.inl k₁) 1 + Finsupp.single (.inr k₂) 1 +
      Finsupp.single (.inl k₃) 1 + Finsupp.single (.inr k₄) 1
  have hc := coeff_quarticX (1 : ℂ) ![k₁, k₂, k₃, k₄] q
  simp only [MvPowerSeries.X_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    MvPowerSeries.monomial_mul_monomial, mul_one, map_smul, MvPowerSeries.coeff_monomial,
    smul_eq_mul] at hc
  by_cases h1 : q = quarticMonomial ![k₁, k₂, k₃, k₄]
  · exact h1.symm
  · have hc' : (1 : ℂ) = if q = quarticMonomial ![k₁, k₂, k₃, k₄] then 1 else 0 := by
      simpa [q] using hc
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1] at hc'
    exact absurd hc' one_ne_zero

private lemma quarticMonomial_eq_single_fn (ks : Fin 4 → Freq 1) :
    quarticMonomial (d := 1) ks =
      Finsupp.single (.inl (ks 0)) 1 + Finsupp.single (.inr (ks 1)) 1 +
        Finsupp.single (.inl (ks 2)) 1 + Finsupp.single (.inr (ks 3)) 1 := by
  have hks : ks = ![ks 0, ks 1, ks 2, ks 3] := by ext i j; fin_cases i <;> rfl
  rw [hks]; exact quarticMonomial_eq_single (ks 0) (ks 1) (ks 2) (ks 3)

private lemma quarticMonomial_finOne (k₁ k₂ k₃ k₄ : ℤ) :
    quarticMonomial (d := 1) ![finOne k₁, finOne k₂, finOne k₃, finOne k₄] =
      mon1 [k₁, k₃] [k₂, k₄] := by
  rw [quarticMonomial_eq_single]
  ext v; simp only [mon1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  abel_nf

private lemma var_eq_finOne (v : FourierVar 1) :
    ∃ k : ℤ, v = .inl (finOne k) ∨ v = .inr (finOne k) := by
  cases v with
  | inl f => exact ⟨f 0, Or.inl (by congr 1; ext i; fin_cases i; rfl)⟩
  | inr f => exact ⟨f 0, Or.inr (by congr 1; ext i; fin_cases i; rfl)⟩

private lemma mon1_eq_iff_count (a₁ b₁ a₂ b₂ : List ℤ) :
    mon1 a₁ b₁ = mon1 a₂ b₂ ↔
      (∀ k, a₁.count k = a₂.count k) ∧ (∀ k, b₁.count k = b₂.count k) := by
  refine ⟨fun h ↦ ⟨fun k ↦ by simpa using DFunLike.congr_fun h (.inl (finOne k)),
    fun k ↦ by simpa using DFunLike.congr_fun h (.inr (finOne k))⟩, fun ⟨ha, hb⟩ ↦ ?_⟩
  ext v; obtain ⟨k, rfl | rfl⟩ := var_eq_finOne v <;> simp [ha, hb]

private lemma two_count_add_count_le {α : Type*} [DecidableEq α] (x y : α) (l : List α)
    (hxy : x ≠ y) : l.count x + l.count y ≤ l.length := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [List.count_cons, List.length_cons, beq_iff_eq]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) hxy
    · omega
    · omega
    · omega

private lemma coeff_nlsH1_mon1 (a b : List ℤ) :
    MvPowerSeries.coeff (mon1 a b) (nlsH1 1) =
      if a.length = 2 ∧ b.length = 2 ∧ a.sum = b.sum then
        ((if a[0]! = a[1]! then (1 : ℂ) else 2) *
          (if b[0]! = b[1]! then (1 : ℂ) else 2)) * (Complex.I / 4)
      else 0 := by
  classical
  have h1 : ∀ ks : Fin 4 → Freq 1,
      mon1 a b = quarticMonomial ks → ks 0 - ks 1 + ks 2 - ks 3 = 0 →
        a.length = 2 ∧ b.length = 2 ∧ a.sum = b.sum := by
    intro ks hq hmom
    have hdeg := congrArg monomialDeg hq
    rw [monomialDeg_mon1, quarticMonomial_eq_single_fn] at hdeg
    simp only [map_add, monomialDeg_single] at hdeg
    have hnet := congrArg netMomentum hq
    rw [netMomentum_mon1, quarticMonomial_eq_single_fn] at hnet
    simp only [map_add, netMomentum_single_inl, netMomentum_single_inr, Nat.cast_one,
      one_smul] at hnet
    have hz : finOne (a.sum - b.sum) = 0 := by
      rw [hnet]; ext i
      have hi := congrFun hmom i
      simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.zero_apply] at hi ⊢; omega
    have hsum0 : a.sum - b.sum = 0 := congrFun hz 0
    have ha_ge : 2 ≤ a.length := by
      have ha_c' : (mon1 a b) (.inl (ks 0)) + (mon1 a b) (.inl (ks 2)) =
          if ks 0 = ks 2 then 4 else 2 := by
        rw [hq, quarticMonomial_eq_single_fn]
        simp only [Finsupp.add_apply, Finsupp.single_apply, Sum.inl.injEq, reduceCtorEq,
          ↓reduceIte, add_zero]
        by_cases h02 : ks 0 = ks 2
        · rw [h02]; simp
        · simp [h02, Ne.symm h02]
      by_cases h02 : ks 0 0 = ks 2 0
      · have h02' : ks 0 = ks 2 := by ext i; fin_cases i; exact h02
        have hq0 : (mon1 a b) (.inl (ks 0)) = 2 := by
          rw [hq, quarticMonomial_eq_single_fn, h02']; simp
        rw [mon1_apply_inl_fin] at hq0
        have := List.count_le_length (a := ks 0 0) (l := a); omega
      · have := two_count_add_count_le (ks 0 0) (ks 2 0) a h02
        have hne : ks 0 ≠ ks 2 := fun he ↦ h02 (congrFun he 0)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at ha_c'
        rw [mon1_apply_inl_fin, mon1_apply_inl_fin] at ha_c'; omega
    have hb_ge : 2 ≤ b.length := by
      have hb_c' : (mon1 a b) (.inr (ks 1)) + (mon1 a b) (.inr (ks 3)) =
          if ks 1 = ks 3 then 4 else 2 := by
        rw [hq, quarticMonomial_eq_single_fn]
        simp only [Finsupp.add_apply, Finsupp.single_apply, Sum.inr.injEq, reduceCtorEq,
          ↓reduceIte, zero_add]
        by_cases h13 : ks 1 = ks 3
        · rw [h13]; simp
        · simp [h13, Ne.symm h13]
      by_cases h13 : ks 1 0 = ks 3 0
      · have h13' : ks 1 = ks 3 := by ext i; fin_cases i; exact h13
        have hq1 : (mon1 a b) (.inr (ks 1)) = 2 := by
          rw [hq, quarticMonomial_eq_single_fn, h13']; simp
        rw [mon1_apply_inr_fin] at hq1
        have := List.count_le_length (a := ks 1 0) (l := b); omega
      · have := two_count_add_count_le (ks 1 0) (ks 3 0) b h13
        have hne : ks 1 ≠ ks 3 := fun he ↦ h13 (congrFun he 0)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hb_c'
        rw [mon1_apply_inr_fin, mon1_apply_inr_fin] at hb_c'; omega
    exact ⟨by omega, by omega, by omega⟩
  rw [coeff_nlsH1]; simp_rw [coeff_quarticX]
  by_cases hcond : a.length = 2 ∧ b.length = 2 ∧ a.sum = b.sum
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
    obtain ⟨ha2, hb2, hsum⟩ := hcond
    rcases a with _ | ⟨x₁, _ | ⟨x₂, _ | _⟩⟩ <;> simp at ha2
    rcases b with _ | ⟨y₁, _ | ⟨y₂, _ | _⟩⟩ <;> simp at hb2
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    let S : Finset (Fin 4 → Freq 1) :=
      { ![finOne x₁, finOne y₁, finOne x₂, finOne y₂],
        ![finOne x₁, finOne y₂, finOne x₂, finOne y₁],
        ![finOne x₂, finOne y₁, finOne x₁, finOne y₂],
        ![finOne x₂, finOne y₂, finOne x₁, finOne y₁] }
    rw [tsum_eq_sum (s := S)]
    · have hS_mem : ∀ ks ∈ S, ks 0 - ks 1 + ks 2 - ks 3 = 0 ∧
          mon1 [x₁, x₂] [y₁, y₂] = quarticMonomial ks := fun ks hks ↦ by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hks
        rcases hks with rfl | rfl | rfl | rfl <;>
        · refine ⟨?_, ?_⟩
          · ext i; simp only [Pi.sub_apply, Pi.add_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply, finOne_apply]; omega
          · rw [quarticMonomial_finOne, mon1_eq_iff_count]
            constructor <;> intro k <;> simp [List.count_cons] <;> omega
      have hterm_val : ∀ ks ∈ S,
          (if ks 0 - ks 1 + ks 2 - ks 3 = 0 then
            if mon1 [x₁, x₂] [y₁, y₂] = quarticMonomial ks then Complex.I / 4 else 0
          else 0) = Complex.I / 4 := fun ks hks ↦ by
        have hm := hS_mem ks hks; simp [hm.1, hm.2]
      rw [Finset.sum_congr rfl hterm_val]
      simp only [Finset.sum_const, nsmul_eq_mul]
      by_cases hx : x₁ = x₂ <;> by_cases hy : y₁ = y₂
      · subst hx; subst hy
        have hS1 : S = {![finOne x₁, finOne y₁, finOne x₁, finOne y₁]} := by ext ks; simp [S]
        rw [hS1, Finset.card_singleton]; simp
      · have hS2 : S = {![finOne x₁, finOne y₁, finOne x₁, finOne y₂],
            ![finOne x₁, finOne y₂, finOne x₁, finOne y₁]} := by subst hx; ext ks; simp [S]
        have hne : ![finOne x₁, finOne y₁, finOne x₁, finOne y₂] ≠
            ![finOne x₁, finOne y₂, finOne x₁, finOne y₁] := fun h ↦ by
          have := congrFun (congrFun h 1) 0; simp only [Matrix.cons_val_one] at this; exact hy this
        rw [hS2, Finset.card_pair hne]; simp [hx, hy]
      · have hS2 : S = {![finOne x₁, finOne y₁, finOne x₂, finOne y₁],
            ![finOne x₂, finOne y₁, finOne x₁, finOne y₁]} := by subst hy; ext ks; simp [S]
        have hne : ![finOne x₁, finOne y₁, finOne x₂, finOne y₁] ≠
            ![finOne x₂, finOne y₁, finOne x₁, finOne y₁] := fun h ↦ by
          have := congrFun (congrFun h 0) 0
          simp only [Matrix.cons_val_zero, finOne_apply] at this; exact hx this
        rw [hS2, Finset.card_pair hne]; simp [hx, hy]
      · have hne12 : ![finOne x₁, finOne y₁, finOne x₂, finOne y₂] ≠
            ![finOne x₁, finOne y₂, finOne x₂, finOne y₁] := fun h ↦ by
          have := congrFun (congrFun h 1) 0; simp only [Matrix.cons_val_one] at this; exact hy this
        have hne13 : ![finOne x₁, finOne y₁, finOne x₂, finOne y₂] ≠
            ![finOne x₂, finOne y₁, finOne x₁, finOne y₂] := fun h ↦ by
          have := congrFun (congrFun h 0) 0
          simp only [Matrix.cons_val_zero, finOne_apply] at this; exact hx this
        have hne14 : ![finOne x₁, finOne y₁, finOne x₂, finOne y₂] ≠
            ![finOne x₂, finOne y₂, finOne x₁, finOne y₁] := fun h ↦ by
          have := congrFun (congrFun h 0) 0
          simp only [Matrix.cons_val_zero, finOne_apply] at this; exact hx this
        have hne23 : ![finOne x₁, finOne y₂, finOne x₂, finOne y₁] ≠
            ![finOne x₂, finOne y₁, finOne x₁, finOne y₂] := fun h ↦ by
          have := congrFun (congrFun h 0) 0
          simp only [Matrix.cons_val_zero, finOne_apply] at this; exact hx this
        have hne24 : ![finOne x₁, finOne y₂, finOne x₂, finOne y₁] ≠
            ![finOne x₂, finOne y₂, finOne x₁, finOne y₁] := fun h ↦ by
          have := congrFun (congrFun h 0) 0
          simp only [Matrix.cons_val_zero, finOne_apply] at this; exact hx this
        have hne34 : ![finOne x₂, finOne y₁, finOne x₁, finOne y₂] ≠
            ![finOne x₂, finOne y₂, finOne x₁, finOne y₁] := fun h ↦ by
          have := congrFun (congrFun h 1) 0; simp only [Matrix.cons_val_one] at this; exact hy this
        rw [Finset.card_insert_of_notMem (by simp [hne12, hne13, hne14]),
          Finset.card_insert_of_notMem (by simp [hne23, hne24]),
          Finset.card_pair hne34]
        simp [hx, hy]; ring
    · intro ks hks
      refine ite_eq_right_iff.mpr fun _ ↦ ite_eq_right_iff.mpr fun hm ↦ absurd ?_ hks
      have hks_fn : quarticMonomial ![finOne (ks 0 0), finOne (ks 1 0),
          finOne (ks 2 0), finOne (ks 3 0)] = quarticMonomial ks := by
        congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl
      have hm' : mon1 [x₁, x₂] [y₁, y₂] = mon1 [ks 0 0, ks 2 0] [ks 1 0, ks 3 0] := by
        rw [hm, ← hks_fn, quarticMonomial_finOne]
      have ha_c := (mon1_eq_iff_count _ _ _ _).mp hm'
      have hx0 : ks 0 0 = x₁ ∨ ks 0 0 = x₂ := by
        have hmem : ks 0 0 ∈ [x₁, x₂] := by
          rw [← List.count_pos_iff, ha_c.1 (ks 0 0)]; simp [List.count_cons]
        simpa [List.mem_cons] using hmem
      have hx2 : ks 2 0 = x₁ ∨ ks 2 0 = x₂ := by
        have hmem : ks 2 0 ∈ [x₁, x₂] := by
          rw [← List.count_pos_iff, ha_c.1 (ks 2 0)]; simp [List.count_cons]
        simpa [List.mem_cons] using hmem
      have hy1 : ks 1 0 = y₁ ∨ ks 1 0 = y₂ := by
        have hmem : ks 1 0 ∈ [y₁, y₂] := by
          rw [← List.count_pos_iff, ha_c.2 (ks 1 0)]; simp [List.count_cons]
        simpa [List.mem_cons] using hmem
      have hy3 : ks 3 0 = y₁ ∨ ks 3 0 = y₂ := by
        have hmem : ks 3 0 ∈ [y₁, y₂] := by
          rw [← List.count_pos_iff, ha_c.2 (ks 3 0)]; simp [List.count_cons]
        simpa [List.mem_cons] using hmem
      have ha_s : ks 0 0 + ks 2 0 = x₁ + x₂ := by
        have h0 := ha_c.1 x₁; have h1 := ha_c.1 x₂
        rcases hx0 with h0' | h0' <;> rcases hx2 with h2' | h2' <;>
          simp [h0', h2', List.count_cons] at h0 h1 ⊢ <;> omega
      have hb_s : ks 1 0 + ks 3 0 = y₁ + y₂ := by
        have h0 := ha_c.2 y₁; have h1 := ha_c.2 y₂
        rcases hy1 with h1' | h1' <;> rcases hy3 with h3' | h3' <;>
          simp [h1', h3', List.count_cons] at h0 h1 ⊢ <;> omega
      have hks_eq : ks = ![finOne (ks 0 0), finOne (ks 1 0), finOne (ks 2 0), finOne (ks 3 0)] := by
        ext i j; fin_cases i <;> fin_cases j <;> rfl
      rw [hks_eq]
      rcases hx0 with hx0 | hx0 <;> rcases hy1 with hy1 | hy1
      · have : ks 2 0 = x₂ := by omega
        have : ks 3 0 = y₂ := by omega
        simp [S, hx0, hy1, ‹ks 2 0 = x₂›, ‹ks 3 0 = y₂›]
      · have : ks 2 0 = x₂ := by omega
        have : ks 3 0 = y₁ := by omega
        simp [S, hx0, hy1, ‹ks 2 0 = x₂›, ‹ks 3 0 = y₁›]
      · have : ks 2 0 = x₁ := by omega
        have : ks 3 0 = y₂ := by omega
        simp [S, hx0, hy1, ‹ks 2 0 = x₁›, ‹ks 3 0 = y₂›]
      · have : ks 2 0 = x₁ := by omega
        have : ks 3 0 = y₁ := by omega
        simp [S, hx0, hy1, ‹ks 2 0 = x₁›, ‹ks 3 0 = y₁›]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
    have hz : ∀ ks : Fin 4 → Freq 1,
        (if ks 0 - ks 1 + ks 2 - ks 3 = 0 then
          if mon1 a b = quarticMonomial ks then (Complex.I / 4 : ℂ) else 0
        else 0) = 0 := fun ks ↦
      ite_eq_right_iff.mpr fun hmom ↦ ite_eq_right_iff.mpr fun hm ↦
        absurd (h1 ks hm hmom) hcond
    simp_rw [hz]; exact tsum_zero

/-! ### Part 2: Canonical Antidiagonal Splits and Formal Bracket Evaluation -/

private lemma coeff_fourierPoissonBracket_eq_sum_antidiag_deg {df : ℕ}
    {f g : FourierSeries 1} (hf_mom : IsMomentumConserving f) (hf_deg : IsHomogeneousOfDeg df f)
    (m : FourierVar 1 →₀ ℕ) :
    MvPowerSeries.coeff m (fourierPoissonBracket f g) =
      ∑ p ∈ (Finset.antidiagonal m).filter (fun p ↦ monomialDeg p.1 = df - 1),
        ((let k₁ := -netMomentum p.1;
          ((p.1 (.inl k₁) + 1 : ℕ) : ℂ) * ((p.2 (.inr k₁) + 1 : ℕ) : ℂ) *
            MvPowerSeries.coeff (p.1 + Finsupp.single (.inl k₁) 1) f *
            MvPowerSeries.coeff (p.2 + Finsupp.single (.inr k₁) 1) g) -
         (let k₂ := netMomentum p.1;
          ((p.1 (.inr k₂) + 1 : ℕ) : ℂ) * ((p.2 (.inl k₂) + 1 : ℕ) : ℂ) *
            MvPowerSeries.coeff (p.1 + Finsupp.single (.inr k₂) 1) f *
            MvPowerSeries.coeff (p.2 + Finsupp.single (.inl k₂) 1) g)) := by
  classical
  let S : Finset (Freq 1) := (Finset.antidiagonal m).image (fun p ↦ -netMomentum p.1) ∪
    (Finset.antidiagonal m).image (fun p ↦ netMomentum p.1)
  rw [coeff_fourierPoissonBracket, tsum_eq_sum (s := S)]
  · simp_rw [map_sub, MvPowerSeries.coeff_mul]
    rw [Finset.sum_sub_distrib, Finset.sum_comm (s := S),
      Finset.sum_comm (s := S) (t := Finset.antidiagonal m)]
    have hsplit1 : ∀ p ∈ Finset.antidiagonal m,
        (∑ k ∈ S, MvPowerSeries.coeff p.1 (MvPowerSeries.pderiv (R := ℂ) (.inl k) f) *
          MvPowerSeries.coeff p.2 (MvPowerSeries.pderiv (R := ℂ) (.inr k) g)) =
        if monomialDeg p.1 = df - 1 then
          let k₁ := -netMomentum p.1
          ((p.1 (.inl k₁) + 1 : ℕ) : ℂ) * ((p.2 (.inr k₁) + 1 : ℕ) : ℂ) *
            MvPowerSeries.coeff (p.1 + Finsupp.single (.inl k₁) 1) f *
            MvPowerSeries.coeff (p.2 + Finsupp.single (.inr k₁) 1) g
        else 0 := fun p hp ↦ by
      have hk_mem : -netMomentum p.1 ∈ S :=
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
      by_cases hdeg : monomialDeg p.1 = df - 1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hdeg h, Finset.sum_eq_single (-netMomentum p.1)]
        · rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv]; push_cast; ring
        · intro k _ hkne
          by_cases hnz : MvPowerSeries.coeff (p.1 + Finsupp.single (.inl k) 1) f = 0
          · simp [MvPowerSeries.coeff_pderiv, hnz]
          · exfalso; have hm0 := (isMomentumConserving_iff f).mp hf_mom _ hnz
            simp only [map_add, netMomentum_single_inl, Nat.cast_one, one_smul,
              add_eq_zero_iff_eq_neg'] at hm0
            exact hkne hm0
        · intro h; exact absurd hk_mem h
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]; refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hnz : MvPowerSeries.coeff (p.1 + Finsupp.single (.inl k) 1) f = 0
        · simp [MvPowerSeries.coeff_pderiv, hnz]
        · exfalso; have hd := (isHomogeneousOfDeg_iff df f).mp hf_deg _ hnz
          rw [map_add, monomialDeg_single] at hd; omega
    have hsplit2 : ∀ p ∈ Finset.antidiagonal m,
        (∑ k ∈ S, MvPowerSeries.coeff p.1 (MvPowerSeries.pderiv (R := ℂ) (.inr k) f) *
          MvPowerSeries.coeff p.2 (MvPowerSeries.pderiv (R := ℂ) (.inl k) g)) =
        if monomialDeg p.1 = df - 1 then
          let k₂ := netMomentum p.1
          ((p.1 (.inr k₂) + 1 : ℕ) : ℂ) * ((p.2 (.inl k₂) + 1 : ℕ) : ℂ) *
            MvPowerSeries.coeff (p.1 + Finsupp.single (.inr k₂) 1) f *
            MvPowerSeries.coeff (p.2 + Finsupp.single (.inl k₂) 1) g
        else 0 := fun p hp ↦ by
      have hk_mem : netMomentum p.1 ∈ S :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
      by_cases hdeg : monomialDeg p.1 = df - 1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hdeg h, Finset.sum_eq_single (netMomentum p.1)]
        · rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv]; push_cast; ring
        · intro k _ hkne
          by_cases hnz : MvPowerSeries.coeff (p.1 + Finsupp.single (.inr k) 1) f = 0
          · simp [MvPowerSeries.coeff_pderiv, hnz]
          · exfalso; have hm0 := (isMomentumConserving_iff f).mp hf_mom _ hnz
            simp only [map_add, netMomentum_single_inr, Nat.cast_one, one_smul,
              add_neg_eq_zero] at hm0
            exact hkne hm0.symm
        · intro h; exact absurd hk_mem h
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]; refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hnz : MvPowerSeries.coeff (p.1 + Finsupp.single (.inr k) 1) f = 0
        · simp [MvPowerSeries.coeff_pderiv, hnz]
        · exfalso; have hd := (isHomogeneousOfDeg_iff df f).mp hf_deg _ hnz
          rw [map_add, monomialDeg_single] at hd; omega
    rw [Finset.sum_congr rfl hsplit1, Finset.sum_congr rfl hsplit2,
      ← Finset.sum_sub_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> simp
  · intro k hk; by_contra hnz
    rw [map_sub] at hnz
    by_cases h1 : MvPowerSeries.coeff m (MvPowerSeries.pderiv (R := ℂ) (.inl k) f *
        MvPowerSeries.pderiv (R := ℂ) (.inr k) g) ≠ 0
    · rw [MvPowerSeries.coeff_mul] at h1
      obtain ⟨p, hp, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
      have hfp := left_ne_zero_of_mul hpne; rw [MvPowerSeries.coeff_pderiv] at hfp
      have hm0 := (isMomentumConserving_iff f).mp hf_mom _ (left_ne_zero_of_mul hfp)
      simp only [map_add, netMomentum_single_inl, Nat.cast_one, one_smul,
        add_eq_zero_iff_eq_neg'] at hm0
      exact hk (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, hp, hm0.symm⟩))
    · push Not at h1
      have h2 : MvPowerSeries.coeff m (MvPowerSeries.pderiv (R := ℂ) (.inr k) f *
          MvPowerSeries.pderiv (R := ℂ) (.inl k) g) ≠ 0 :=
        fun h0 ↦ hnz (by rw [h1, h0, sub_zero])
      rw [MvPowerSeries.coeff_mul] at h2
      obtain ⟨p, hp, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
      have hfp := left_ne_zero_of_mul hpne; rw [MvPowerSeries.coeff_pderiv] at hfp
      have hm0 := (isMomentumConserving_iff f).mp hf_mom _ (left_ne_zero_of_mul hfp)
      simp only [map_add, netMomentum_single_inr, Nat.cast_one, one_smul, add_neg_eq_zero] at hm0
      exact hk (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, hm0⟩))

/-- All ordered two-way splittings of a list of integer frequencies. -/
@[expose] def splitsOfList : List ℤ → List (List ℤ × List ℤ)
  | [] => [([], [])]
  | x :: xs => (splitsOfList xs).flatMap fun ⟨l, r⟩ ↦ [(x :: l, r), (l, x :: r)]

private lemma mem_splitsOfList_iff (xs : List ℤ) :
    ∀ lr ∈ splitsOfList xs, ∀ k, xs.count k = lr.1.count k + lr.2.count k := by
  induction xs with
  | nil => simp [splitsOfList]
  | cons x xs ih =>
    intro lr hlr k
    simp only [splitsOfList, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hlr
    obtain ⟨⟨l, r⟩, hmem, rfl | rfl⟩ := hlr <;>
    · have hc := ih ⟨l, r⟩ hmem k
      simp only [List.count_cons, beq_iff_eq] at hc ⊢; split_ifs <;> omega

private lemma mon1_add_eq_mon1 (a₁ b₁ a₂ b₂ : List ℤ) :
    mon1 a₁ b₁ + mon1 a₂ b₂ = mon1 (a₁ ++ a₂) (b₁ ++ b₂) := by
  ext v; obtain ⟨k, rfl | rfl⟩ := var_eq_finOne v <;> simp [List.count_append]

private lemma mon1_split_image (a b : List ℤ) :
    ∀ p ∈ Finset.antidiagonal (mon1 a b),
      ∃ l₁ r₁ l₂ r₂, (l₁, l₂) ∈ splitsOfList a ∧ (r₁, r₂) ∈ splitsOfList b ∧
        p = (mon1 l₁ r₁, mon1 l₂ r₂) := by
  intro ⟨p₁, p₂⟩ hp
  rw [Finset.mem_antidiagonal] at hp
  have hle₁ : ∀ v, p₁ v ≤ mon1 a b v := fun v ↦ by
    have := DFunLike.congr_fun hp v; simp only [Finsupp.add_apply] at this; omega
  have ha_ex : ∀ xs : List ℤ, ∀ f : ℤ → ℕ, (∀ k, f k ≤ xs.count k) →
      ∃ l₁ l₂, (l₁, l₂) ∈ splitsOfList xs ∧ ∀ k, l₁.count k = f k := by
    intro xs
    induction xs with
    | nil =>
      intro f hf
      refine ⟨[], [], by simp [splitsOfList], fun k ↦ by
        have hk := hf k; rw [List.count_nil] at hk; simp; omega⟩
    | cons x xs ih =>
      intro f hf
      by_cases hfx : 0 < f x
      · let f' : ℤ → ℕ := fun k ↦ if k = x then f x - 1 else f k
        have hf' : ∀ k, f' k ≤ xs.count k := fun k ↦ by
          have hk := hf k; rw [List.count_cons] at hk; dsimp only [f']
          split_ifs with heq
          · subst heq; simp at hk; omega
          · have hbeq : (x == k) = false := beq_false_of_ne (Ne.symm heq)
            rw [hbeq] at hk; simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hk; exact hk
        obtain ⟨l₁, l₂, hmem, hc⟩ := ih f' hf'
        refine ⟨x :: l₁, l₂, ?_, fun k ↦ ?_⟩
        · simp only [splitsOfList, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
          exact ⟨(l₁, l₂), hmem, Or.inl rfl⟩
        · have hk := hc k; rw [List.count_cons]; dsimp only [f'] at hk
          by_cases heq : k = x
          · subst heq; simp only [beq_self_eq_true, ↓reduceIte] at hk ⊢; omega
          · have hbeq : (x == k) = false := beq_false_of_ne (Ne.symm heq)
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte, add_zero]
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h heq] at hk; exact hk
      · have hf' : ∀ k, f k ≤ xs.count k := fun k ↦ by
          have hk := hf k; rw [List.count_cons] at hk
          by_cases heq : k = x
          · subst heq; omega
          · have hbeq : (x == k) = false := beq_false_of_ne (Ne.symm heq)
            rw [hbeq] at hk; simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hk; exact hk
        obtain ⟨l₁, l₂, hmem, hc⟩ := ih f hf'
        refine ⟨l₁, x :: l₂, ?_, hc⟩
        simp only [splitsOfList, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨(l₁, l₂), hmem, Or.inr rfl⟩
  obtain ⟨l₁, l₂, hl_mem, hl_c⟩ := ha_ex a (fun k ↦ p₁ (.inl (finOne k)))
    (fun k ↦ by simpa using hle₁ (.inl (finOne k)))
  obtain ⟨r₁, r₂, hr_mem, hr_c⟩ := ha_ex b (fun k ↦ p₁ (.inr (finOne k)))
    (fun k ↦ by simpa using hle₁ (.inr (finOne k)))
  refine ⟨l₁, r₁, l₂, r₂, hl_mem, hr_mem, Prod.ext ?_ ?_⟩
  · ext v; obtain ⟨k, rfl | rfl⟩ := var_eq_finOne v <;> [simp [hl_c k]; simp [hr_c k]]
  · ext v; have hv := DFunLike.congr_fun hp v; simp only [Finsupp.add_apply] at hv
    obtain ⟨k, rfl | rfl⟩ := var_eq_finOne v
    · have hsc := mem_splitsOfList_iff a (l₁, l₂) hl_mem k
      have h1 := mon1_apply_inl a b k; have h3 := mon1_apply_inl l₂ r₂ k; have hc := hl_c k
      change p₁ (.inl (finOne k)) + p₂ (.inl (finOne k)) = mon1 a b (.inl (finOne k)) at hv
      change p₂ (.inl (finOne k)) = mon1 l₂ r₂ (.inl (finOne k))
      dsimp only at hsc; rw [h1] at hv; rw [h3, ← hc] at *; omega
    · have hsc := mem_splitsOfList_iff b (r₁, r₂) hr_mem k
      have h1 := mon1_apply_inr a b k; have h3 := mon1_apply_inr l₂ r₂ k; have hc := hr_c k
      change p₁ (.inr (finOne k)) + p₂ (.inr (finOne k)) = mon1 a b (.inr (finOne k)) at hv
      change p₂ (.inr (finOne k)) = mon1 l₂ r₂ (.inr (finOne k))
      dsimp only at hsc; rw [h1] at hv; rw [h3, ← hc] at *; omega

/-- Degree-`d` ordered splittings of `(a, b)`. -/
@[expose] def splitsOfDeg (d : ℕ) (a b : List ℤ) :
    List ((List ℤ × List ℤ) × (List ℤ × List ℤ)) :=
  (splitsOfList a).flatMap fun p ↦
    ((splitsOfList b).filter fun q ↦ p.1.length + q.1.length == d).map fun q ↦ (p, q)

private lemma mem_splitsOfDeg_iff {d : ℕ} {a b : List ℤ}
    {x : (List ℤ × List ℤ) × (List ℤ × List ℤ)} :
    x ∈ splitsOfDeg d a b ↔
      x.1 ∈ splitsOfList a ∧ x.2 ∈ splitsOfList b ∧ x.1.1.length + x.2.1.length = d := by
  simp only [splitsOfDeg, List.mem_flatMap, List.mem_map, List.mem_filter, beq_iff_eq]
  exact ⟨by rintro ⟨p, hp, q, ⟨hq, hlen⟩, rfl⟩; exact ⟨hp, hq, hlen⟩,
    by rintro ⟨hx1, hx2, hlen⟩; exact ⟨x.1, hx1, x.2, ⟨hx2, hlen⟩, rfl⟩⟩

private noncomputable def antidiagMon1PairsDeg (d : ℕ) (a b : List ℤ) :
    Finset ((FourierVar 1 →₀ ℕ) × (FourierVar 1 →₀ ℕ)) :=
  (splitsOfDeg d a b).toFinset.image fun x ↦ (mon1 x.1.1 x.2.1, mon1 x.1.2 x.2.2)

private lemma antidiagMon1PairsDeg_eq (d : ℕ) (a b : List ℤ) :
    antidiagMon1PairsDeg d a b =
      (Finset.antidiagonal (mon1 a b)).filter (fun p ↦ monomialDeg p.1 = d) := by
  ext ⟨p₁, p₂⟩
  simp only [antidiagMon1PairsDeg, Finset.mem_image, List.mem_toFinset, mem_splitsOfDeg_iff,
    Finset.mem_filter, Finset.mem_antidiagonal, Prod.ext_iff]
  constructor
  · rintro ⟨⟨⟨l₁, l₂⟩, ⟨r₁, r₂⟩⟩, ⟨hl, hr, hlen⟩, rfl, rfl⟩
    refine ⟨?_, by simp [hlen]⟩
    rw [mon1_add_eq_mon1, mon1_eq_iff_count]
    exact ⟨fun k ↦ by simpa [List.count_append] using (mem_splitsOfList_iff a (l₁, l₂) hl k).symm,
      fun k ↦ by simpa [List.count_append] using (mem_splitsOfList_iff b (r₁, r₂) hr k).symm⟩
  · rintro ⟨hp, hdeg⟩
    obtain ⟨l₁, r₁, l₂, r₂, hl, hr, heq⟩ := mon1_split_image a b (p₁, p₂)
      (Finset.mem_antidiagonal.mpr hp)
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp heq
    have hlen : l₁.length + r₁.length = d := by
      have hm := congrArg monomialDeg h1; rw [monomialDeg_mon1] at hm
      dsimp only at h1 hm; rw [← hm, ← hdeg]
    exact ⟨((l₁, l₂), (r₁, r₂)), ⟨hl, hr, hlen⟩, h1.symm, h2.symm⟩

private lemma netMomentum_neg_mon1 (a b : List ℤ) :
    -netMomentum (mon1 a b) = finOne (b.sum - a.sum) := by
  rw [netMomentum_mon1]; ext i; simp

/-- Insertion helper into a sorted list of integers. -/
@[expose] def insSortInt (x : ℤ) : List ℤ → List ℤ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insSortInt x ys

/-- Insertion sort on `List ℤ`. -/
@[expose] def sortInt : List ℤ → List ℤ
  | [] => []
  | x :: xs => insSortInt x (sortInt xs)

private lemma count_insSortInt (x k : ℤ) (l : List ℤ) :
    (insSortInt x l).count k = (x :: l).count k := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    dsimp only [insSortInt]; split_ifs
    · rfl
    · rw [List.count_cons, List.count_cons, ih, List.count_cons, List.count_cons]; ring

private lemma count_sortInt (l : List ℤ) (k : ℤ) : (sortInt l).count k = l.count k := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [sortInt]; rw [count_insSortInt, List.count_cons, List.count_cons, ih]

private lemma sortedLE_insSortInt (x : ℤ) {l : List ℤ} (hl : l.SortedLE) :
    (insSortInt x l).SortedLE := by
  induction l with
  | nil => exact List.sortedLE_iff_pairwise.mpr (List.pairwise_singleton _ _)
  | cons y ys ih =>
    dsimp only [insSortInt]
    split_ifs with hxy
    · rw [List.sortedLE_iff_pairwise, List.pairwise_cons]
      refine ⟨fun z hz ↦ ?_, hl.pairwise⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hxy
      · exact le_trans hxy ((List.pairwise_cons.mp hl.pairwise).1 z hz')
    · have htail := List.pairwise_cons.mp hl.pairwise
      have ih' := ih (List.sortedLE_iff_pairwise.mpr htail.2)
      rw [List.sortedLE_iff_pairwise, List.pairwise_cons]
      refine ⟨fun z hz ↦ ?_, ih'.pairwise⟩
      have hc : 0 < (insSortInt x ys).count z := List.count_pos_iff.mpr hz
      rw [count_insSortInt, List.count_pos_iff, List.mem_cons] at hc
      rcases hc with rfl | hmem <;> [omega; exact htail.1 z hmem]

private lemma sortedLE_sortInt (l : List ℤ) : (sortInt l).SortedLE := by
  induction l with
  | nil => exact List.sortedLE_iff_pairwise.mpr List.Pairwise.nil
  | cons x _ ih => exact sortedLE_insSortInt x ih

private lemma mon1_sortInt_eq (a b : List ℤ) : mon1 (sortInt a) (sortInt b) = mon1 a b := by
  rw [mon1_eq_iff_count]; exact ⟨count_sortInt a, count_sortInt b⟩

/-- Canonicalizes a four-way monomial split by sorting each frequency list. -/
@[expose] def canonSplit (x : (List ℤ × List ℤ) × (List ℤ × List ℤ)) :
    (List ℤ × List ℤ) × (List ℤ × List ℤ) :=
  ((sortInt x.1.1, sortInt x.1.2), (sortInt x.2.1, sortInt x.2.2))

/-- Canonicalized duplicate-free list of degree-`d` splits of `(a, b)`. -/
@[expose] def canonSplitsOfDeg (d : ℕ) (a b : List ℤ) :
    List ((List ℤ × List ℤ) × (List ℤ × List ℤ)) :=
  ((splitsOfDeg d a b).map canonSplit).dedup

private lemma mem_canonSplitsOfDeg_sorted {d : ℕ} {a b : List ℤ}
    {x : (List ℤ × List ℤ) × (List ℤ × List ℤ)} (hx : x ∈ canonSplitsOfDeg d a b) :
    x.1.1.SortedLE ∧ x.1.2.SortedLE ∧ x.2.1.SortedLE ∧ x.2.2.SortedLE := by
  simp only [canonSplitsOfDeg, List.mem_dedup, List.mem_map] at hx
  obtain ⟨y, _, rfl⟩ := hx
  exact ⟨sortedLE_sortInt _, sortedLE_sortInt _, sortedLE_sortInt _, sortedLE_sortInt _⟩

private lemma list_eq_of_count_sorted {a b : List ℤ} (ha : a.SortedLE) (hb : b.SortedLE)
    (hc : ∀ k, a.count k = b.count k) : a = b :=
  (List.perm_iff_count.mpr hc).eq_of_pairwise' ha.pairwise hb.pairwise

private lemma mon1_pair_injOn_canon (d : ℕ) (a b : List ℤ) :
    ∀ x ∈ canonSplitsOfDeg d a b, ∀ y ∈ canonSplitsOfDeg d a b,
      (mon1 x.1.1 x.2.1, mon1 x.1.2 x.2.2) = (mon1 y.1.1 y.2.1, mon1 y.1.2 y.2.2) → x = y := by
  intro x hx y hy heq
  obtain ⟨hx11, hx12, hx21, hx22⟩ := mem_canonSplitsOfDeg_sorted hx
  obtain ⟨hy11, hy12, hy21, hy22⟩ := mem_canonSplitsOfDeg_sorted hy
  obtain ⟨heq1, heq2⟩ := Prod.ext_iff.mp heq
  rw [mon1_eq_iff_count] at heq1 heq2
  have e1 := list_eq_of_count_sorted hx11 hy11 heq1.1
  have e2 := list_eq_of_count_sorted hx12 hy12 heq2.1
  have e3 := list_eq_of_count_sorted hx21 hy21 heq1.2
  have e4 := list_eq_of_count_sorted hx22 hy22 heq2.2
  ext1 <;> ext1 <;> assumption

private lemma image_canonSplitsOfDeg_eq (d : ℕ) (a b : List ℤ) :
    (canonSplitsOfDeg d a b).toFinset.image
        (fun x ↦ (mon1 x.1.1 x.2.1, mon1 x.1.2 x.2.2)) =
      antidiagMon1PairsDeg d a b := by
  ext p
  simp only [Finset.mem_image, List.mem_toFinset, canonSplitsOfDeg, List.mem_dedup, List.mem_map,
    antidiagMon1PairsDeg]
  constructor
  · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨y, hy, Prod.ext (mon1_sortInt_eq y.1.1 y.2.1).symm
      (mon1_sortInt_eq y.1.2 y.2.2).symm⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨canonSplit y, ⟨y, hy, rfl⟩, ?_⟩
    exact Prod.ext (mon1_sortInt_eq y.1.1 y.2.1) (mon1_sortInt_eq y.1.2 y.2.2)

private lemma list_sum_map_of_nodup {α : Type*} [DecidableEq α] (L : List α) (hnd : L.Nodup)
    (φ : α → ℂ) : (∑ x ∈ L.toFinset, φ x) = (L.map φ).sum := by
  induction L with
  | nil => simp
  | cons a xs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.toFinset_cons, Finset.sum_insert (by simp [hnd.1]), List.map_cons, List.sum_cons,
      ih hnd.2]

private lemma coeff_fourierPoissonBracket_mon1_eval {df : ℕ} {f g : FourierSeries 1}
    (hf_mom : IsMomentumConserving f) (hf_deg : IsHomogeneousOfDeg df f)
    (evalF evalG : List ℤ → List ℤ → ℂ)
    (hF : ∀ l r, MvPowerSeries.coeff (mon1 l r) f = evalF l r)
    (hG : ∀ l r, MvPowerSeries.coeff (mon1 l r) g = evalG l r) (a b : List ℤ) :
    MvPowerSeries.coeff (mon1 a b) (fourierPoissonBracket f g) =
      ((canonSplitsOfDeg (df - 1) a b).map fun x ↦
        let k₁ := x.2.1.sum - x.1.1.sum
        let k₂ := x.1.1.sum - x.2.1.sum
        (((x.1.1.count k₁ + 1 : ℕ) : ℂ) * ((x.2.2.count k₁ + 1 : ℕ) : ℂ) *
            evalF (k₁ :: x.1.1) x.2.1 * evalG x.1.2 (k₁ :: x.2.2) -
         ((x.2.1.count k₂ + 1 : ℕ) : ℂ) * ((x.1.2.count k₂ + 1 : ℕ) : ℂ) *
            evalF x.1.1 (k₂ :: x.2.1) * evalG (k₂ :: x.1.2) x.2.2)).sum := by
  rw [coeff_fourierPoissonBracket_eq_sum_antidiag_deg hf_mom hf_deg,
    ← antidiagMon1PairsDeg_eq (df - 1) a b, ← image_canonSplitsOfDeg_eq, Finset.sum_image]
  · have hnd : (canonSplitsOfDeg (df - 1) a b).Nodup := List.nodup_dedup _
    rw [← list_sum_map_of_nodup (canonSplitsOfDeg (df - 1) a b) hnd]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp only
    rw [netMomentum_neg_mon1, netMomentum_mon1, mon1_apply_inl, mon1_apply_inr,
      mon1_apply_inr, mon1_apply_inl, mon1_add_single_inl, mon1_add_single_inr,
      mon1_add_single_inr, mon1_add_single_inl, hF, hG, hF, hG]
  · intro x hx y hy heq
    exact mon1_pair_injOn_canon (df - 1) a b x (List.mem_toFinset.mp hx)
      y (List.mem_toFinset.mp hy) heq

/-! ### Part 3: Rational Evaluators and `MvPowerSeries.coeff` Correspondence -/

/-- Computes the quadratic phase `∑_{k ∈ a} k² - ∑_{k ∈ b} k²` of a `d = 1` monomial list. -/
@[expose] def listPhase1 (a b : List ℤ) : ℤ := (a.map (· ^ 2)).sum - (b.map (· ^ 2)).sum

private lemma monomialPhase_mon1_eq_listPhase1 (a b : List ℤ) :
    monomialPhase (mon1 a b) = listPhase1 a b := monomialPhase_mon1 a b

/-- Computable rational coefficient of `nlsH1 1 / I` on `mon1 a b`. -/
def evalH1Q (a b : List ℤ) : ℚ :=
  match sortInt a, sortInt b with
  | [x₁, x₂], [y₁, y₂] =>
    if x₁ + x₂ == y₁ + y₂ then
      (((if x₁ == x₂ then 1 else 2) * (if y₁ == y₂ then 1 else 2) : ℕ) : ℚ) / 4
    else 0
  | _, _ => 0

/-- Computable rational coefficient of `resPart 0 (nlsH1 1) / I` on `mon1 a b`. -/
def evalH1ResQ (a b : List ℤ) : ℚ := if listPhase1 a b = 0 then evalH1Q a b else 0

/-- Computable rational coefficient of `nonResPart 0 (nlsH1 1) / I` on `mon1 a b`. -/
def evalH1NrQ (a b : List ℤ) : ℚ := if listPhase1 a b ≠ 0 then evalH1Q a b else 0

/-- Computable rational coefficient of `bnfGenerator 1 0 1` on `mon1 a b`. -/
def evalF1Q (a b : List ℤ) : ℚ :=
  if listPhase1 a b ≠ 0 then evalH1Q a b / ((listPhase1 a b : ℚ) / 2) else 0

/-- Computable rational coefficient of `nlsH0 1 / I` on `mon1 a b`. -/
def evalH0Q (a b : List ℤ) : ℚ :=
  match a, b with
  | [x], [y] => if x = y then ((x ^ 2 : ℤ) : ℚ) / 2 else 0
  | _, _ => 0

/-- Computable rational kernel for `fourierPoissonBracket f g` when `f` has degree `df`. -/
def evalBracketQ (df : ℕ) (evalF evalG : List ℤ → List ℤ → ℚ) (a b : List ℤ) : ℚ :=
  ((canonSplitsOfDeg (df - 1) a b).map fun x ↦
    let k₁ := x.2.1.sum - x.1.1.sum
    let k₂ := x.1.1.sum - x.2.1.sum
    (((x.1.1.count k₁ + 1 : ℕ) : ℚ) * ((x.2.2.count k₁ + 1 : ℕ) : ℚ) *
        evalF (k₁ :: x.1.1) x.2.1 * evalG x.1.2 (k₁ :: x.2.2) -
     ((x.2.1.count k₂ + 1 : ℕ) : ℚ) * ((x.1.2.count k₂ + 1 : ℕ) : ℚ) *
        evalF x.1.1 (k₂ :: x.2.1) * evalG (k₂ :: x.1.2) x.2.2)).sum

/-- Exact coefficient formula for `nlsH1 1` on `mon1 a b`. -/
theorem evalH1Q_eq_coeff (a b : List ℤ) :
    MvPowerSeries.coeff (mon1 a b) (nlsH1 1) = (evalH1Q a b : ℂ) * Complex.I := by
  rw [← mon1_sortInt_eq a b, coeff_nlsH1_mon1]
  dsimp only [evalH1Q]
  rcases ha : sortInt a with _ | ⟨x₁, _ | ⟨x₂, _ | _⟩⟩ <;>
    rcases hb : sortInt b with _ | ⟨y₁, _ | ⟨y₂, _ | _⟩⟩
  all_goals try (simp; done)
  simp only [List.length_cons, List.length_nil, List.sum_cons, List.sum_nil, add_zero, beq_iff_eq]
  split_ifs with hsum hx hy <;> simp_all <;> ring

/-- Exact coefficient formula for `nlsH0 1` on `mon1 a b`. -/
theorem coeff_nlsH0_mon1 (a b : List ℤ) :
    MvPowerSeries.coeff (mon1 a b) (nlsH0 1) = (evalH0Q a b : ℂ) * Complex.I := by
  have h0 : ∀ k : ℤ,
      mon1 [k] [k] = Finsupp.single (.inl (finOne k)) 1 + Finsupp.single (.inr (finOne k)) 1 := by
    intro k; simp [mon1]
  have hzero : ∀ a' b' : List ℤ, a'.length ≠ 1 ∨ b'.length ≠ 1 →
      MvPowerSeries.coeff (mon1 a' b') (nlsH0 1) = 0 := fun a' b' hlen ↦ by
    by_contra hnz
    have hdeg := (isHomogeneousOfDeg_iff _ _).mp (isHomogeneousOfDeg_nlsH0 1) _ hnz
    rw [monomialDeg_mon1] at hdeg; rw [coeff_nlsH0] at hnz
    obtain ⟨k, hk⟩ : ∃ k : Freq 1, (if mon1 a' b' =
        Finsupp.single (.inl k) 1 + Finsupp.single (.inr k) 1 then
        Complex.I / 2 * (freqNormSq k : ℂ) else 0) ≠ 0 := by
      by_contra! hall; exact hnz (by simp [hall])
    split_ifs at hk with heq
    · have h1 := DFunLike.congr_fun heq (.inl k); have h2 := DFunLike.congr_fun heq (.inr k)
      rw [mon1_apply_inl_fin] at h1; rw [mon1_apply_inr_fin] at h2
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_apply,
        reduceCtorEq, ↓reduceIte, add_zero, zero_add] at h1 h2
      have ha1 := List.count_le_length (a := k 0) (l := a')
      have hb1 := List.count_le_length (a := k 0) (l := b'); omega
    · exact hk rfl
  rcases a with _ | ⟨x, _ | ⟨x', xs⟩⟩ <;> rcases b with _ | ⟨y, _ | ⟨y', ys⟩⟩
  all_goals try (rw [hzero _ _ (by simp)]; simp [evalH0Q]; done)
  simp only [evalH0Q]
  by_cases hxy : x = y
  · subst hxy; rw [h0 x, coeff_nlsH0, tsum_eq_single (finOne x)]
    · simp; ring
    · intro k' hk'; rw [ite_eq_right_iff]; intro heq; exfalso; apply hk'
      have h1 := DFunLike.congr_fun heq (.inl (finOne x))
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_apply,
        Sum.inl.injEq, reduceCtorEq, ↓reduceIte, add_zero] at h1
      split_ifs at h1 with heq'; exact heq'
  · simp only [hxy, ↓reduceIte, Rat.cast_zero, zero_mul]; rw [coeff_nlsH0]
    have hz : ∀ k : Freq 1,
        (if mon1 [x] [y] = Finsupp.single (.inl k) 1 + Finsupp.single (.inr k) 1 then
          Complex.I / 2 * (freqNormSq k : ℂ) else 0) = 0 := fun k ↦
      ite_eq_right_iff.mpr fun hm ↦ by
        have hnet := congrArg netMomentum hm
        simp only [netMomentum_mon1, List.sum_cons, List.sum_nil, add_zero, map_add,
          netMomentum_single_inl, Nat.cast_one, one_smul, netMomentum_single_inr,
          add_neg_cancel] at hnet
        have hnet0 := congrFun hnet 0; simp only [finOne_apply, Pi.zero_apply] at hnet0
        exact absurd hnet0 (sub_ne_zero.mpr hxy)
    simp_rw [hz]; exact tsum_zero

/-- Evaluates `resPart 0 f` on `mon1 a b` from an evaluator for `f`. -/
theorem coeff_resPart0_mon1 {f : FourierSeries 1} (ev : List ℤ → List ℤ → ℂ)
    (hf : ∀ a b, MvPowerSeries.coeff (mon1 a b) f = ev a b) (a b : List ℤ) :
    MvPowerSeries.coeff (mon1 a b) (resPart 0 f) =
      if listPhase1 a b = 0 then ev a b else 0 := by
  rw [coeff_resPart, monomialPhase_mon1_eq_listPhase1, hf]
  have hiff : |(listPhase1 a b : ℝ)| ≤ 0 ↔ listPhase1 a b = 0 := by
    rw [abs_nonpos_iff]; exact Int.cast_eq_zero
  simp only [hiff]

/-- Evaluates `nonResPart 0 f` on `mon1 a b` from an evaluator for `f`. -/
theorem coeff_nonResPart0_mon1 {f : FourierSeries 1} (ev : List ℤ → List ℤ → ℂ)
    (hf : ∀ a b, MvPowerSeries.coeff (mon1 a b) f = ev a b) (a b : List ℤ) :
    MvPowerSeries.coeff (mon1 a b) (nonResPart 0 f) =
      if listPhase1 a b ≠ 0 then ev a b else 0 := by
  rw [coeff_nonResPart, monomialPhase_mon1_eq_listPhase1, hf]
  have hiff : (0 : ℝ) < |(listPhase1 a b : ℝ)| ↔ listPhase1 a b ≠ 0 := by
    rw [abs_pos]; exact Int.cast_ne_zero
  simp only [hiff]

/-- Evaluates `nonResPhaseFilter 0 f` on `mon1 a b` from an evaluator for `f`. -/
theorem coeff_nonResPhaseFilter0_mon1 {f : FourierSeries 1} (ev : List ℤ → List ℤ → ℂ)
    (hf : ∀ a b, MvPowerSeries.coeff (mon1 a b) f = ev a b) (a b : List ℤ) :
    MvPowerSeries.coeff (mon1 a b) (nonResPhaseFilter 0 f) =
      if listPhase1 a b ≠ 0 then ev a b / ((Complex.I / 2) * (listPhase1 a b : ℂ)) else 0 := by
  rw [coeff_nonResPhaseFilter, monomialPhase_mon1_eq_listPhase1, hf]
  have hiff : (0 : ℝ) < |(listPhase1 a b : ℝ)| ↔ listPhase1 a b ≠ 0 := by
    rw [abs_pos]; exact Int.cast_ne_zero
  simp only [hiff]

/-- Exact coefficient formula for `resPart 0 (nlsH1 1)` on `mon1 a b`. -/
theorem evalH1ResQ_eq_coeff (a b : List ℤ) :
    MvPowerSeries.coeff (mon1 a b) (resPart 0 (nlsH1 1)) = (evalH1ResQ a b : ℂ) * Complex.I := by
  rw [coeff_resPart0_mon1 _ evalH1Q_eq_coeff]; dsimp only [evalH1ResQ]
  split_ifs <;> simp

/-- Exact coefficient formula for `nonResPart 0 (nlsH1 1)` on `mon1 a b`. -/
theorem evalH1NrQ_eq_coeff (a b : List ℤ) :
    MvPowerSeries.coeff (mon1 a b) (nonResPart 0 (nlsH1 1)) = (evalH1NrQ a b : ℂ) * Complex.I := by
  rw [coeff_nonResPart0_mon1 _ evalH1Q_eq_coeff]; dsimp only [evalH1NrQ]
  split_ifs <;> simp

private lemma coeff_nonResPhaseFilter_div_eq {f : FourierSeries 1} {ev : List ℤ → List ℤ → ℚ}
    (hf : ∀ l r, MvPowerSeries.coeff (mon1 l r) f = (ev l r : ℂ) * Complex.I)
    (a b : List ℤ) :
    MvPowerSeries.coeff (mon1 a b) (nonResPhaseFilter 0 f) =
      ((if listPhase1 a b ≠ 0 then ev a b / ((listPhase1 a b : ℚ) / 2) else 0 : ℚ) : ℂ) := by
  rw [coeff_nonResPhaseFilter0_mon1 _ hf]
  by_cases hφ : listPhase1 a b = 0
  · simp [hφ]
  · simp only [ne_eq, hφ, not_false_eq_true, ↓reduceIte]
    have hφc : (listPhase1 a b : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hφ
    push_cast; field_simp [Complex.I_ne_zero, hφc]

/-- Exact coefficient formula for `bnfGenerator 1 0 1` on `mon1 a b`. -/
theorem evalF1Q_eq_coeff (a b : List ℤ) :
    MvPowerSeries.coeff (mon1 a b) (bnfGenerator 1 0 1) = (evalF1Q a b : ℂ) := by
  rw [bnfGenerator_one_eq_nonResPhaseFilter]
  exact coeff_nonResPhaseFilter_div_eq evalH1Q_eq_coeff a b

private lemma list_sum_mul_const (l : List ℂ) (c : ℂ) : (l.map fun x ↦ x * c).sum = l.sum * c := by
  induction l with | nil => simp | cons _ _ ih => simp [ih, add_mul]

/-- Evaluates `fourierPoissonBracket f g` on `mon1 a b` for `I`-valued `f` and real-valued `g`. -/
theorem evalBracketQ_imag_real {df : ℕ} {f g : FourierSeries 1}
    (hf_mom : IsMomentumConserving f) (hf_deg : IsHomogeneousOfDeg df f)
    {evalF evalG : List ℤ → List ℤ → ℚ}
    (hF : ∀ l r, MvPowerSeries.coeff (mon1 l r) f = (evalF l r : ℂ) * Complex.I)
    (hG : ∀ l r, MvPowerSeries.coeff (mon1 l r) g = (evalG l r : ℂ)) (a b : List ℤ) :
    MvPowerSeries.coeff (mon1 a b) (fourierPoissonBracket f g) =
      (evalBracketQ df evalF evalG a b : ℂ) * Complex.I := by
  rw [coeff_fourierPoissonBracket_mon1_eval hf_mom hf_deg _ _ hF hG a b]
  dsimp only [evalBracketQ]
  rw [Rat.cast_list_sum, ← list_sum_mul_const, List.map_map, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun x _ ↦ ?_)
  dsimp only [Function.comp_apply]; push_cast; ring

/-- Rational kernel for `{H₁, F₁} / I`. -/
def evalH1F1Q (a b : List ℤ) : ℚ := evalBracketQ 4 evalH1Q evalF1Q a b
/-- Rational kernel for `{H₀, F₁} / I`. -/
def evalH0F1Q (a b : List ℤ) : ℚ := evalBracketQ 2 evalH0Q evalF1Q a b
/-- Rational kernel for `{{H₀, F₁}, F₁} / I`. -/
def evalH0F1_F1Q (a b : List ℤ) : ℚ := evalBracketQ 4 evalH0F1Q evalF1Q a b
/-- Rational kernel for `{{H₁, F₁}, F₁} / I`. -/
def evalH1F1_F1Q (a b : List ℤ) : ℚ := evalBracketQ 6 evalH1F1Q evalF1Q a b
/-- Rational kernel for `{{{H₀, F₁}, F₁}, F₁} / I`. -/
def evalH0F1_F1_F1Q (a b : List ℤ) : ℚ := evalBracketQ 6 evalH0F1_F1Q evalF1Q a b
/-- Rational kernel for `({H₁, F₁} + (1/2){{H₀, F₁}, F₁}) / I`. -/
def evalC3Q (a b : List ℤ) : ℚ := evalH1F1Q a b + (1 / 2 : ℚ) * evalH0F1_F1Q a b
/-- Rational kernel for `bnfGenerator 1 0 2`. -/
def evalF2Q (a b : List ℤ) : ℚ :=
  if listPhase1 a b ≠ 0 then evalC3Q a b / ((listPhase1 a b : ℚ) / 2) else 0
/-- Rational kernel for `{H₁^{res}, F₂} / I`. -/
def evalH1ResF2Q (a b : List ℤ) : ℚ := evalBracketQ 4 evalH1ResQ evalF2Q a b
/-- Rational kernel for `{{H₀, F₁}, F₂} / I`. -/
def evalH0F1_F2Q (a b : List ℤ) : ℚ := evalBracketQ 4 evalH0F1Q evalF2Q a b
/-- Rational kernel for `{H₁, F₁}_Φ^{non-res}` (the literal half-`F₂` term). -/
def evalF2HalfQ (a b : List ℤ) : ℚ :=
  if listPhase1 a b ≠ 0 then evalH1F1Q a b / ((listPhase1 a b : ℚ) / 2) else 0
/-- Rational kernel for `{H₁^{res}, F₂^{half}} / I`. -/
def evalH1ResF2HalfQ (a b : List ℤ) : ℚ := evalBracketQ 4 evalH1ResQ evalF2HalfQ a b
/-- Rational kernel for `{{H₀, F₁}, F₂^{half}} / I`. -/
def evalH0F1_F2HalfQ (a b : List ℤ) : ℚ := evalBracketQ 4 evalH0F1Q evalF2HalfQ a b
/-- Rational kernel for the degree-`8` bracket sum entering `bnfGenerator 1 0 3`. -/
def evalC4Q (a b : List ℤ) : ℚ :=
  (1 / 2 : ℚ) * evalH1F1_F1Q a b + evalH1ResF2Q a b + (1 / 6 : ℚ) * evalH0F1_F1_F1Q a b
/-- Rational kernel for `bnfGenerator 1 0 3`. -/
def evalF3Q (a b : List ℤ) : ℚ :=
  if listPhase1 a b ≠ 0 then evalC4Q a b / ((listPhase1 a b : ℚ) / 2) else 0

/-- Definitional identity for `evalH1Q`. -/
theorem evalH1Q_def (a b : List ℤ) : evalH1Q a b =
    match sortInt a, sortInt b with
    | [x₁, x₂], [y₁, y₂] =>
      if x₁ + x₂ == y₁ + y₂ then
        (((if x₁ == x₂ then 1 else 2) * (if y₁ == y₂ then 1 else 2) : ℕ) : ℚ) / 4
      else 0
    | _, _ => 0 := by dsimp only [evalH1Q]; rfl

/-- Definitional identity for `evalH1ResQ`. -/
theorem evalH1ResQ_def (a b : List ℤ) :
    evalH1ResQ a b = if listPhase1 a b = 0 then evalH1Q a b else 0 := by
  dsimp only [evalH1ResQ]

/-- Definitional identity for `evalH1NrQ`. -/
theorem evalH1NrQ_def (a b : List ℤ) :
    evalH1NrQ a b = if listPhase1 a b ≠ 0 then evalH1Q a b else 0 := by
  dsimp only [evalH1NrQ]

/-- Definitional identity for `evalF1Q`. -/
theorem evalF1Q_def (a b : List ℤ) :
    evalF1Q a b =
      if listPhase1 a b ≠ 0 then evalH1Q a b / ((listPhase1 a b : ℚ) / 2) else 0 := by
  dsimp only [evalF1Q]

/-- Definitional identity for `evalH0Q`. -/
theorem evalH0Q_def (a b : List ℤ) : evalH0Q a b =
    match a, b with
    | [x], [y] => if x = y then ((x ^ 2 : ℤ) : ℚ) / 2 else 0
    | _, _ => 0 := by dsimp only [evalH0Q]; rfl

/-- Definitional identity for `evalBracketQ`. -/
theorem evalBracketQ_def (df : ℕ) (evalF evalG : List ℤ → List ℤ → ℚ) (a b : List ℤ) :
    evalBracketQ df evalF evalG a b =
      ((canonSplitsOfDeg (df - 1) a b).map fun x ↦
        let k₁ := x.2.1.sum - x.1.1.sum
        let k₂ := x.1.1.sum - x.2.1.sum
        (((x.1.1.count k₁ + 1 : ℕ) : ℚ) * ((x.2.2.count k₁ + 1 : ℕ) : ℚ) *
            evalF (k₁ :: x.1.1) x.2.1 * evalG x.1.2 (k₁ :: x.2.2) -
         ((x.2.1.count k₂ + 1 : ℕ) : ℚ) * ((x.1.2.count k₂ + 1 : ℕ) : ℚ) *
            evalF x.1.1 (k₂ :: x.2.1) * evalG (k₂ :: x.1.2) x.2.2)).sum := by
  dsimp only [evalBracketQ]

/-- Definitional identity for `evalH1F1Q`. -/
theorem evalH1F1Q_def (a b : List ℤ) : evalH1F1Q a b = evalBracketQ 4 evalH1Q evalF1Q a b := by
  dsimp only [evalH1F1Q]

/-- Definitional identity for `evalH0F1_F1Q`. -/
theorem evalH0F1_F1Q_def (a b : List ℤ) :
    evalH0F1_F1Q a b = evalBracketQ 4 evalH0F1Q evalF1Q a b := by
  dsimp only [evalH0F1_F1Q]

/-- Definitional identity for `evalH1F1_F1Q`. -/
theorem evalH1F1_F1Q_def (a b : List ℤ) :
    evalH1F1_F1Q a b = evalBracketQ 6 evalH1F1Q evalF1Q a b := by
  dsimp only [evalH1F1_F1Q]

/-- Definitional identity for `evalH0F1_F1_F1Q`. -/
theorem evalH0F1_F1_F1Q_def (a b : List ℤ) :
    evalH0F1_F1_F1Q a b = evalBracketQ 6 evalH0F1_F1Q evalF1Q a b := by
  dsimp only [evalH0F1_F1_F1Q]

/-- Definitional identity for `evalC3Q`. -/
theorem evalC3Q_def (a b : List ℤ) :
    evalC3Q a b = evalH1F1Q a b + (1 / 2 : ℚ) * evalH0F1_F1Q a b := by
  dsimp only [evalC3Q]

/-- Definitional identity for `evalF2Q`. -/
theorem evalF2Q_def (a b : List ℤ) :
    evalF2Q a b =
      if listPhase1 a b ≠ 0 then evalC3Q a b / ((listPhase1 a b : ℚ) / 2) else 0 := by
  dsimp only [evalF2Q]

/-- Definitional identity for `evalH1ResF2Q`. -/
theorem evalH1ResF2Q_def (a b : List ℤ) :
    evalH1ResF2Q a b = evalBracketQ 4 evalH1ResQ evalF2Q a b := by
  dsimp only [evalH1ResF2Q]

/-- Definitional identity for `evalH0F1_F2Q`. -/
theorem evalH0F1_F2Q_def (a b : List ℤ) :
    evalH0F1_F2Q a b = evalBracketQ 4 evalH0F1Q evalF2Q a b := by
  dsimp only [evalH0F1_F2Q]

/-- Definitional identity for `evalF2HalfQ`. -/
theorem evalF2HalfQ_def (a b : List ℤ) :
    evalF2HalfQ a b =
      if listPhase1 a b ≠ 0 then evalH1F1Q a b / ((listPhase1 a b : ℚ) / 2) else 0 := by
  dsimp only [evalF2HalfQ]

/-- Definitional identity for `evalH1ResF2HalfQ`. -/
theorem evalH1ResF2HalfQ_def (a b : List ℤ) :
    evalH1ResF2HalfQ a b = evalBracketQ 4 evalH1ResQ evalF2HalfQ a b := by
  dsimp only [evalH1ResF2HalfQ]

/-- Definitional identity for `evalH0F1_F2HalfQ`. -/
theorem evalH0F1_F2HalfQ_def (a b : List ℤ) :
    evalH0F1_F2HalfQ a b = evalBracketQ 4 evalH0F1Q evalF2HalfQ a b := by
  dsimp only [evalH0F1_F2HalfQ]

/-- Definitional identity for `evalC4Q`. -/
theorem evalC4Q_def (a b : List ℤ) :
    evalC4Q a b =
      (1 / 2 : ℚ) * evalH1F1_F1Q a b + evalH1ResF2Q a b + (1 / 6 : ℚ) * evalH0F1_F1_F1Q a b := by
  dsimp only [evalC4Q]

/-- Definitional identity for `evalF3Q`. -/
theorem evalF3Q_def (a b : List ℤ) :
    evalF3Q a b =
      if listPhase1 a b ≠ 0 then evalC4Q a b / ((listPhase1 a b : ℚ) / 2) else 0 := by
  dsimp only [evalF3Q]

/-- Exact coefficient formula for `{nlsH1 1, bnfGenerator 1 0 1}` on `mon1 a b`. -/
theorem evalH1F1Q_eq_coeff (a b : List ℤ) :
    MvPowerSeries.coeff (mon1 a b) (fourierPoissonBracket (nlsH1 1) (bnfGenerator 1 0 1)) =
      (evalH1F1Q a b : ℂ) * Complex.I :=
  evalBracketQ_imag_real (isMomentumConserving_nlsH1 1) (isHomogeneousOfDeg_nlsH1 1)
    evalH1Q_eq_coeff evalF1Q_eq_coeff a b

/-- Exact coefficient formula for `{nlsH0 1, bnfGenerator 1 0 1}` on `mon1 a b`. -/
theorem evalH0F1Q_eq_coeff (a b : List ℤ) :
    MvPowerSeries.coeff (mon1 a b) (fourierPoissonBracket (nlsH0 1) (bnfGenerator 1 0 1)) =
      (evalH0F1Q a b : ℂ) * Complex.I :=
  evalBracketQ_imag_real (isMomentumConserving_nlsH0 1) (isHomogeneousOfDeg_nlsH0 1)
    coeff_nlsH0_mon1 evalF1Q_eq_coeff a b

private lemma evalBracket_H0F1_imag_real {g : FourierSeries 1} {evalG : List ℤ → List ℤ → ℚ}
    (hG : ∀ l r, MvPowerSeries.coeff (mon1 l r) g = (evalG l r : ℂ)) (a b : List ℤ) :
    MvPowerSeries.coeff (mon1 a b)
      (fourierPoissonBracket (fourierPoissonBracket (nlsH0 1) (bnfGenerator 1 0 1)) g) =
      (evalBracketQ 4 evalH0F1Q evalG a b : ℂ) * Complex.I :=
  evalBracketQ_imag_real
    (isMomentumConserving_fourierPoissonBracket (isMomentumConserving_nlsH0 1)
      (isMomentumConserving_bnfGenerator 1 0 1))
    (isHomogeneousOfDeg_fourierPoissonBracket (isHomogeneousOfDeg_nlsH0 1)
      (isHomogeneousOfDeg_bnfGenerator 1 0 (le_refl 1)))
    evalH0F1Q_eq_coeff hG a b

/-- Exact coefficient formula for `{{nlsH0 1, F₁}, F₁}` on `mon1 a b`. -/
theorem evalH0F1_F1Q_eq_coeff (a b : List ℤ) :
    MvPowerSeries.coeff (mon1 a b)
      (fourierPoissonBracket (fourierPoissonBracket (nlsH0 1) (bnfGenerator 1 0 1))
        (bnfGenerator 1 0 1)) = (evalH0F1_F1Q a b : ℂ) * Complex.I :=
  evalBracket_H0F1_imag_real evalF1Q_eq_coeff a b

/-- Exact coefficient formula for `{{nlsH1 1, F₁}, F₁}` on `mon1 a b`. -/
theorem evalH1F1_F1Q_eq_coeff (a b : List ℤ) :
    MvPowerSeries.coeff (mon1 a b)
      (fourierPoissonBracket (fourierPoissonBracket (nlsH1 1) (bnfGenerator 1 0 1))
        (bnfGenerator 1 0 1)) = (evalH1F1_F1Q a b : ℂ) * Complex.I :=
  evalBracketQ_imag_real
    (isMomentumConserving_fourierPoissonBracket (isMomentumConserving_nlsH1 1)
      (isMomentumConserving_bnfGenerator 1 0 1))
    (isHomogeneousOfDeg_fourierPoissonBracket (isHomogeneousOfDeg_nlsH1 1)
      (isHomogeneousOfDeg_bnfGenerator 1 0 (le_refl 1)))
    evalH1F1Q_eq_coeff evalF1Q_eq_coeff a b

/-- Exact coefficient formula for `{{{nlsH0 1, F₁}, F₁}, F₁}` on `mon1 a b`. -/
theorem evalH0F1_F1_F1Q_eq_coeff (a b : List ℤ) :
    MvPowerSeries.coeff (mon1 a b)
      (fourierPoissonBracket (fourierPoissonBracket
        (fourierPoissonBracket (nlsH0 1) (bnfGenerator 1 0 1)) (bnfGenerator 1 0 1))
        (bnfGenerator 1 0 1)) = (evalH0F1_F1_F1Q a b : ℂ) * Complex.I :=
  evalBracketQ_imag_real
    (isMomentumConserving_fourierPoissonBracket
      (isMomentumConserving_fourierPoissonBracket (isMomentumConserving_nlsH0 1)
        (isMomentumConserving_bnfGenerator 1 0 1))
      (isMomentumConserving_bnfGenerator 1 0 1))
    (isHomogeneousOfDeg_fourierPoissonBracket
      (isHomogeneousOfDeg_fourierPoissonBracket (isHomogeneousOfDeg_nlsH0 1)
        (isHomogeneousOfDeg_bnfGenerator 1 0 (le_refl 1)))
      (isHomogeneousOfDeg_bnfGenerator 1 0 (le_refl 1)))
    evalH0F1_F1Q_eq_coeff evalF1Q_eq_coeff a b

/-- Exact coefficient formula for `bnfGenerator 1 0 2` on `mon1 a b`. -/
theorem evalF2Q_eq_coeff (a b : List ℤ) :
    MvPowerSeries.coeff (mon1 a b) (bnfGenerator 1 0 2) = (evalF2Q a b : ℂ) := by
  have hc : ∀ l r, MvPowerSeries.coeff (mon1 l r)
      (fourierPoissonBracket (nlsH1 1) (bnfGenerator 1 0 1) + (2 : ℂ)⁻¹ •
        fourierPoissonBracket (fourierPoissonBracket (nlsH0 1) (bnfGenerator 1 0 1))
          (bnfGenerator 1 0 1)) = (evalC3Q l r : ℂ) * Complex.I := fun l r ↦ by
    simp only [map_add, map_smul, smul_eq_mul, evalH1F1Q_eq_coeff, evalH0F1_F1Q_eq_coeff, evalC3Q]
    push_cast; ring
  rw [bnfGenerator_two, nonResPhiBracket_def, nonResPhiBracket_def,
    ← nonResPhaseFilter_smul, ← nonResPhaseFilter_add]
  exact coeff_nonResPhaseFilter_div_eq hc a b

/-- Exact coefficient formula for `{resPart 0 (nlsH1 1), bnfGenerator 1 0 2}` on `mon1 a b`. -/
theorem evalH1ResF2Q_eq_coeff (a b : List ℤ) :
    MvPowerSeries.coeff (mon1 a b)
      (fourierPoissonBracket (resPart 0 (nlsH1 1)) (bnfGenerator 1 0 2)) =
      (evalH1ResF2Q a b : ℂ) * Complex.I :=
  evalBracketQ_imag_real (isMomentumConserving_resPart 0 (isMomentumConserving_nlsH1 1))
    (isHomogeneousOfDeg_resPart 0 (isHomogeneousOfDeg_nlsH1 1))
    evalH1ResQ_eq_coeff evalF2Q_eq_coeff a b

/-- Exact coefficient formula for `{{nlsH0 1, F₁}, F₂}` on `mon1 a b`. -/
theorem evalH0F1_F2Q_eq_coeff (a b : List ℤ) :
    MvPowerSeries.coeff (mon1 a b)
      (fourierPoissonBracket (fourierPoissonBracket (nlsH0 1) (bnfGenerator 1 0 1))
        (bnfGenerator 1 0 2)) =
      (evalH0F1_F2Q a b : ℂ) * Complex.I :=
  evalBracket_H0F1_imag_real evalF2Q_eq_coeff a b

/-- Exact coefficient formula for `nonResPhiBracket 0 (nlsH1 1) (bnfGenerator 1 0 1)` on
`mon1 a b`. -/
theorem evalF2HalfQ_eq_coeff (a b : List ℤ) :
    MvPowerSeries.coeff (mon1 a b)
      (nonResPhiBracket 0 (nlsH1 1) (bnfGenerator 1 0 1)) = (evalF2HalfQ a b : ℂ) := by
  rw [nonResPhiBracket_def]
  exact coeff_nonResPhaseFilter_div_eq evalH1F1Q_eq_coeff a b

/-- Exact coefficient formula for `{resPart 0 (nlsH1 1), F₂^{half}}` on `mon1 a b`. -/
theorem evalH1ResF2HalfQ_eq_coeff (a b : List ℤ) :
    MvPowerSeries.coeff (mon1 a b)
      (fourierPoissonBracket (resPart 0 (nlsH1 1))
        (nonResPhiBracket 0 (nlsH1 1) (bnfGenerator 1 0 1))) =
      (evalH1ResF2HalfQ a b : ℂ) * Complex.I :=
  evalBracketQ_imag_real (isMomentumConserving_resPart 0 (isMomentumConserving_nlsH1 1))
    (isHomogeneousOfDeg_resPart 0 (isHomogeneousOfDeg_nlsH1 1))
    evalH1ResQ_eq_coeff evalF2HalfQ_eq_coeff a b

/-- Exact coefficient formula for `{{nlsH0 1, F₁}, F₂^{half}}` on `mon1 a b`. -/
theorem evalH0F1_F2HalfQ_eq_coeff (a b : List ℤ) :
    MvPowerSeries.coeff (mon1 a b)
      (fourierPoissonBracket (fourierPoissonBracket (nlsH0 1) (bnfGenerator 1 0 1))
        (nonResPhiBracket 0 (nlsH1 1) (bnfGenerator 1 0 1))) =
      (evalH0F1_F2HalfQ a b : ℂ) * Complex.I :=
  evalBracket_H0F1_imag_real evalF2HalfQ_eq_coeff a b

/-- Exact coefficient formula for `bnfGenerator 1 0 3` on `mon1 a b`. -/
theorem evalF3Q_eq_coeff (a b : List ℤ) :
    MvPowerSeries.coeff (mon1 a b) (bnfGenerator 1 0 3) = (evalF3Q a b : ℂ) := by
  have hc : ∀ l r, MvPowerSeries.coeff (mon1 l r)
      ((2 : ℂ)⁻¹ • fourierPoissonBracket (fourierPoissonBracket (nlsH1 1) (bnfGenerator 1 0 1))
          (bnfGenerator 1 0 1) +
        fourierPoissonBracket (resPart 0 (nlsH1 1)) (bnfGenerator 1 0 2) +
        (6 : ℂ)⁻¹ • fourierPoissonBracket (fourierPoissonBracket
          (fourierPoissonBracket (nlsH0 1) (bnfGenerator 1 0 1)) (bnfGenerator 1 0 1))
          (bnfGenerator 1 0 1)) = (evalC4Q l r : ℂ) * Complex.I := fun l r ↦ by
    simp only [map_add, map_smul, smul_eq_mul, evalH1F1_F1Q_eq_coeff, evalH1ResF2Q_eq_coeff,
      evalH0F1_F1_F1Q_eq_coeff, evalC4Q]
    push_cast; ring
  rw [bnfGenerator_three 1 (le_refl 0), nonResPhiBracket_def, nonResPhiBracket_def,
    nonResPhiBracket_def, ← nonResPhaseFilter_smul, ← nonResPhaseFilter_smul,
    ← nonResPhaseFilter_add, ← nonResPhaseFilter_add]
  exact coeff_nonResPhaseFilter_div_eq hc a b

/-- Negated non-resonant identity `evalH0F1Q = -evalH1NrQ`. -/
theorem evalH0F1Q_eq_neg_evalH1NrQ (a b : List ℤ) :
    evalH0F1Q a b = -evalH1NrQ a b := by
  have hc := congrArg (MvPowerSeries.coeff (mon1 a b))
    (by rw [bnfGenerator_one, fourierPoissonBracket_nlsH0_nlsFirstGenerator 1 (le_refl 0)] :
      fourierPoissonBracket (nlsH0 1) (bnfGenerator 1 0 1) = -nonResPart 0 (nlsH1 1))
  rw [evalH0F1Q_eq_coeff, map_neg, evalH1NrQ_eq_coeff, ← neg_mul] at hc
  have hc' := mul_right_cancel₀ Complex.I_ne_zero hc
  exact Rat.cast_injective (by simpa using hc')

/-- Dispersion phase invariance under list sorting. -/
theorem listPhase1_sort (a b : List ℤ) : listPhase1 (sortInt a) (sortInt b) = listPhase1 a b := by
  have hc := congrArg monomialPhase (mon1_sortInt_eq a b)
  simpa only [monomialPhase_mon1_eq_listPhase1] using hc

/-- Sort invariance of `{H₁, F₁} / I`. -/
theorem evalH1F1Q_sort (a b : List ℤ) : evalH1F1Q (sortInt a) (sortInt b) = evalH1F1Q a b := by
  have hc := congrArg (MvPowerSeries.coeff · (fourierPoissonBracket (nlsH1 1) (bnfGenerator 1 0 1)))
    (mon1_sortInt_eq a b)
  rw [evalH1F1Q_eq_coeff, evalH1F1Q_eq_coeff] at hc
  exact Rat.cast_injective (mul_right_cancel₀ Complex.I_ne_zero hc)

/-- Sort invariance of `{{H₀, F₁}, F₁} / I`. -/
theorem evalH0F1_F1Q_sort (a b : List ℤ) :
    evalH0F1_F1Q (sortInt a) (sortInt b) = evalH0F1_F1Q a b := by
  have hc := congrArg (MvPowerSeries.coeff · (fourierPoissonBracket
    (fourierPoissonBracket (nlsH0 1) (bnfGenerator 1 0 1)) (bnfGenerator 1 0 1)))
    (mon1_sortInt_eq a b)
  rw [evalH0F1_F1Q_eq_coeff, evalH0F1_F1Q_eq_coeff] at hc
  exact Rat.cast_injective (mul_right_cancel₀ Complex.I_ne_zero hc)

/-- Sort invariance of `bnfGenerator 1 0 2`. -/
theorem evalF2Q_sort (a b : List ℤ) : evalF2Q (sortInt a) (sortInt b) = evalF2Q a b := by
  simp only [evalF2Q, evalC3Q, listPhase1_sort, evalH1F1Q_sort, evalH0F1_F1Q_sort]

/-- Sort invariance of `evalF2HalfQ`. -/
theorem evalF2HalfQ_sort (a b : List ℤ) :
    evalF2HalfQ (sortInt a) (sortInt b) = evalF2HalfQ a b := by
  simp only [evalF2HalfQ, listPhase1_sort, evalH1F1Q_sort]

end Papers.arxiv_2505_04547

end
