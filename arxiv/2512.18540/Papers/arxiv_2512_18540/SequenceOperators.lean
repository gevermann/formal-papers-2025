module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Cao, Luca Furieri, "Distributed
   Control of Network Systems in the Space of Stabilizing Graph Neural Network Policies",
   arXiv:2512.18540 (v2), https://arxiv.org/abs/2512.18540. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Sequence Spaces, Causal Operators, and $\mathcal{L}_p$-Gains

Formalization of discrete-time sequence truncation and slicing, canonical $\ell_p$ sequence spaces
and norms, causal and strictly causal sequence operators, $\mathcal{L}_p$-stability,
$\mathcal{L}_p$-gain, and incremental $\mathcal{L}_p$-gain from John Cao and Luca Furieri,
*"Distributed Control of Network Systems in the Space of Stabilizing Graph Neural Network
Policies"* (`arXiv:2512.18540v2`, Section 1.3).

## Main declarations

- **Sequence truncations**: `seqPrefix`, `seqPrefix_def`, `seqPrefix_apply`, `seqPrefix_eq_iff`,
  `seqSlice`, `seqSlice_def`, `seqSlice_apply`, `seqSlice_zero_eq_seqPrefix`, `seqSlice_eq_iff`.
- **$\ell_p$ sequence spaces and norms**: `LpSeq`, `lpNorm`, `lpNorm_def`,
  `memℓp_iff_summable_rpow`, `lpNorm_eq_coe_norm`, `lpNorm_nonneg`, `lpNorm_zero`, `lpNorm_smul`,
  `lpNorm_add_le`, `memℓp_prod`, `lpNorm_prod_sub_snd_eq`.
- **Causality and strict causality**: `IsCausal`, `isCausal_def`, `isCausal_iff`,
  `isCausal_iff_seqPrefix`, `IsStrictlyCausal`, `isStrictlyCausal_def`, `isStrictlyCausal_iff`,
  `IsStrictlyCausal.isCausal`, `isStrictlyCausal_zero_eq`, `isStrictlyCausal_iff_zero_head`,
  `IsCausal.comp`, `IsStrictlyCausal.comp_causal`, `IsCausal.comp_strictlyCausal`.
- **$\mathcal{L}_p$-stability and gains**: `IsLpStable`, `isLpStable_def`, `isLpStable_iff`,
  `HasLpGain`, `hasLpGain_def`, `hasLpGain_iff`, `HasIncrementalLpGain`,
  `hasIncrementalLpGain_def`, `hasIncrementalLpGain_iff`, `HasLpGain.isLpStable`,
  `HasIncrementalLpGain.hasLpGain_of_map_zero`, `HasLpGain.comp`, `HasIncrementalLpGain.comp`,
  `IsLpStable.prod_pair`.

## Source correspondence

- `arXiv:2512.18540v2`, Section 1.3 (*Notation*): `seqPrefix`, `seqSlice`, `LpSeq`, `lpNorm`,
  `IsCausal`, `IsStrictlyCausal`, `IsLpStable`, `HasLpGain`, `HasIncrementalLpGain`.
-/

@[expose] public section

open scoped ENNReal

namespace Papers.arxiv_2512_18540

/-! ### 1. Sequence truncation and slicing -/

section SequenceTruncation

variable {E : Type*}

/-- Finite prefix truncation `x_{t:0} = (x 0, x 1, ..., x t)` of a sequence `x : ℕ → E`. -/
def seqPrefix (x : ℕ → E) (t : ℕ) : Fin (t + 1) → E :=
  fun k ↦ x k.val

/-- Definitional unfolding of `seqPrefix`. -/
theorem seqPrefix_def (x : ℕ → E) (t : ℕ) :
    seqPrefix x t = fun k ↦ x k.val := rfl

/-- Pointwise evaluation of `seqPrefix`. -/
@[simp, grind =]
lemma seqPrefix_apply (x : ℕ → E) (t : ℕ) (k : Fin (t + 1)) :
    seqPrefix x t k = x k.val := rfl

/-- Two sequences have equal prefixes up to `t` if and only if they agree on all `s ≤ t`. -/
theorem seqPrefix_eq_iff (x y : ℕ → E) (t : ℕ) :
    seqPrefix x t = seqPrefix y t ↔ ∀ s ≤ t, x s = y s := by
  refine ⟨fun h s hs ↦ ?_, fun h ↦ funext fun k ↦ h k.val (Nat.lt_succ_iff.mp k.isLt)⟩
  have hk := congr_fun h ⟨s, Nat.lt_succ_of_le hs⟩
  simpa using hk

/-- Contiguous slice `x_{j:i} = (x i, x (i + 1), ..., x j)` of a sequence `x : ℕ → E`. -/
def seqSlice (x : ℕ → E) (i j : ℕ) : Fin (j + 1 - i) → E :=
  fun k ↦ x (i + k.val)

/-- Definitional unfolding of `seqSlice`. -/
theorem seqSlice_def (x : ℕ → E) (i j : ℕ) :
    seqSlice x i j = fun k ↦ x (i + k.val) := rfl

/-- Pointwise evaluation of `seqSlice`. -/
@[simp, grind =]
lemma seqSlice_apply (x : ℕ → E) (i j : ℕ) (k : Fin (j + 1 - i)) :
    seqSlice x i j k = x (i + k.val) := rfl

/-- Slicing from `0` to `t` coincides with `seqPrefix x t`. -/
theorem seqSlice_zero_eq_seqPrefix (x : ℕ → E) (t : ℕ) :
    seqSlice x 0 t = seqPrefix x t := by
  ext k
  simp

/-- Two sequences have equal slices on `i..j` if and only if they agree for all `i ≤ s ≤ j`. -/
theorem seqSlice_eq_iff (x y : ℕ → E) (i j : ℕ) :
    seqSlice x i j = seqSlice y i j ↔ ∀ s, i ≤ s → s ≤ j → x s = y s := by
  refine ⟨fun h s his hsj ↦ ?_, fun h ↦ funext fun k ↦ ?_⟩
  · have hlt : s - i < j + 1 - i := by omega
    have hk := congr_fun h ⟨s - i, hlt⟩
    simpa [Nat.add_sub_cancel' his] using hk
  · have hlt : k.val < j + 1 - i := k.isLt
    exact h (i + k.val) (Nat.le_add_right i k.val) (by omega)

end SequenceTruncation

/-! ### 2. Canonical $\ell_p$ sequence space and norm -/

section LpSequences

/-- Canonical discrete-time $\ell_p$ sequence space over `E` with exponent `ENNReal.ofReal p`. -/
abbrev LpSeq (p : ℝ) (E : Type*) [NormedAddCommGroup E] : Type _ :=
  lp (fun _ : ℕ ↦ E) (ENNReal.ofReal p)

/-- The $\ell_p$ sequence norm `(∑' t : ℕ, ‖x t‖ ^ p) ^ (1 / p)` on `ℕ → E`. -/
noncomputable def lpNorm {E : Type*} [NormedAddCommGroup E] (p : ℝ) (x : ℕ → E) : ℝ :=
  (∑' t : ℕ, ‖x t‖ ^ p) ^ (1 / p)

/-- Definitional unfolding of `lpNorm`. -/
theorem lpNorm_def {E : Type*} [NormedAddCommGroup E] (p : ℝ) (x : ℕ → E) :
    lpNorm p x = (∑' t : ℕ, ‖x t‖ ^ p) ^ (1 / p) := rfl

/-- For `0 < p`, `Memℓp x (ENNReal.ofReal p)` is equivalent to summability of `‖x t‖ ^ p`. -/
theorem memℓp_iff_summable_rpow {E : Type*} [NormedAddCommGroup E]
    {p : ℝ} (hp : 0 < p) (x : ℕ → E) :
    Memℓp x (ENNReal.ofReal p) ↔ Summable (fun t : ℕ ↦ ‖x t‖ ^ p) := by
  have hp' : 0 < (ENNReal.ofReal p).toReal := by
    simpa [ENNReal.toReal_ofReal hp.le] using hp
  simpa [ENNReal.toReal_ofReal hp.le] using memℓp_gen_iff hp' (f := x)

/-- For `0 < p` and `hx : Memℓp x (ENNReal.ofReal p)`, `lpNorm p x` equals the `LpSeq p E` norm
of `⟨x, hx⟩`. -/
theorem lpNorm_eq_coe_norm {E : Type*} [NormedAddCommGroup E]
    {p : ℝ} (hp : 0 < p) (x : ℕ → E) (hx : Memℓp x (ENNReal.ofReal p)) :
    lpNorm p x = ‖(⟨x, hx⟩ : LpSeq p E)‖ := by
  have hp' : 0 < (ENNReal.ofReal p).toReal := by
    simpa [ENNReal.toReal_ofReal hp.le] using hp
  rw [lp.norm_eq_tsum_rpow hp' ⟨x, hx⟩]
  simp [lpNorm_def, ENNReal.toReal_ofReal hp.le]

/-- Nonnegativity of `lpNorm p x`. -/
theorem lpNorm_nonneg {E : Type*} [NormedAddCommGroup E] (p : ℝ) (x : ℕ → E) :
    0 ≤ lpNorm p x :=
  Real.rpow_nonneg (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

/-- For `0 < p`, the `lpNorm` of the zero sequence is `0`. -/
theorem lpNorm_zero {E : Type*} [NormedAddCommGroup E] {p : ℝ} (hp : 0 < p) :
    lpNorm p (0 : ℕ → E) = 0 := by
  rw [lpNorm_def]
  simp only [Pi.zero_apply, norm_zero, Real.zero_rpow hp.ne', tsum_zero, one_div]
  exact Real.zero_rpow (inv_ne_zero hp.ne')

/-- Positive homogeneity of `lpNorm p` under scalar multiplication for `0 < p`. -/
theorem lpNorm_smul {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {p : ℝ} (hp : 0 < p) (c : 𝕜) (x : ℕ → E) :
    lpNorm p (c • x) = ‖c‖ * lpNorm p x := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [lpNorm_zero hp]
  have hc_pos : 0 < ‖c‖ ^ p := Real.rpow_pos_of_pos (norm_pos_iff.mpr hc) p
  have htsum : ∑' t : ℕ, ‖(c • x) t‖ ^ p = ‖c‖ ^ p * ∑' t : ℕ, ‖x t‖ ^ p := by
    have hpt : (fun t : ℕ ↦ ‖(c • x) t‖ ^ p) = fun t : ℕ ↦ ‖c‖ ^ p * ‖x t‖ ^ p := by
      ext t
      rw [Pi.smul_apply, norm_smul, Real.mul_rpow (norm_nonneg c) (norm_nonneg (x t))]
    rw [hpt]
    by_cases hsum : Summable (fun t : ℕ ↦ ‖x t‖ ^ p)
    · exact hsum.tsum_mul_left (‖c‖ ^ p)
    · have hnsum : ¬ Summable (fun t : ℕ ↦ ‖c‖ ^ p * ‖x t‖ ^ p) :=
        (summable_mul_left_iff hc_pos.ne').not.mpr hsum
      rw [tsum_eq_zero_of_not_summable hsum, tsum_eq_zero_of_not_summable hnsum, mul_zero]
  rw [lpNorm_def, htsum,
    Real.mul_rpow hc_pos.le (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul (norm_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one, lpNorm_def]

/-- Minkowski triangle inequality for `lpNorm p` when `1 ≤ p` on `Memℓp` sequences. -/
theorem lpNorm_add_le {E : Type*} [NormedAddCommGroup E]
    {p : ℝ} (hp : 1 ≤ p) {x y : ℕ → E}
    (hx : Memℓp x (ENNReal.ofReal p)) (hy : Memℓp y (ENNReal.ofReal p)) :
    lpNorm p (x + y) ≤ lpNorm p x + lpNorm p y := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hFact : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  rw [lpNorm_eq_coe_norm hp_pos x hx, lpNorm_eq_coe_norm hp_pos y hy,
    lpNorm_eq_coe_norm hp_pos (x + y) (hx.add hy)]
  exact norm_add_le (⟨x, hx⟩ : LpSeq p E) (⟨y, hy⟩ : LpSeq p E)

private lemma lpNorm_rpow_eq_tsum {E : Type*} [NormedAddCommGroup E]
    {p : ℝ} (hp : 0 < p) (x : ℕ → E) :
    (lpNorm p x) ^ p = ∑' t : ℕ, ‖x t‖ ^ p := by
  rw [lpNorm_def, ← Real.rpow_mul (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    one_div_mul_cancel hp.ne', Real.rpow_one]

/-- Pairwise sequence of `Memℓp` sequences belongs to `Memℓp` with respect to the product norm. -/
theorem memℓp_prod {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [NormedAddCommGroup H₂]
    {q : ℝ≥0∞} {f : ℕ → H₁} {g : ℕ → H₂} (hf : Memℓp f q) (hg : Memℓp g q) :
    Memℓp (fun t ↦ (f t, g t)) q :=
  (hf.norm.add hg.norm).mono fun t ↦ by
    change ‖(f t, g t)‖ ≤ ‖f t‖ + ‖g t‖
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))

/-- If two product sequences agree in their second coordinate and differ by `(w t).1` in the
first, their difference has the same `lpNorm` as `fun t ↦ (w t).1`. -/
theorem lpNorm_prod_sub_snd_eq {U W : Type*} [NormedAddCommGroup U] [NormedAddCommGroup W]
    (p : ℝ) (u u_hat w : ℕ → U × W)
    (h1 : ∀ t, (u t).1 - (u_hat t).1 = (w t).1)
    (h2 : ∀ t, (u t).2 = (u_hat t).2) :
    lpNorm p (fun t ↦ u t - u_hat t) = lpNorm p (fun t ↦ (w t).1) := by
  have hnorm : ∀ t, ‖u t - u_hat t‖ = ‖(w t).1‖ := fun t ↦ by
    change ‖((u t).1 - (u_hat t).1, (u t).2 - (u_hat t).2)‖ = ‖(w t).1‖
    rw [Prod.norm_def, h1 t, h2 t, sub_self, norm_zero, max_eq_left (norm_nonneg _)]
  simp only [lpNorm_def, hnorm]

end LpSequences

/-! ### 3. Causality and strict causality -/

section Causality

variable {E F G : Type*}

/-- An operator `A : (ℕ → E) → (ℕ → F)` is *causal* if `A x t` depends only on `x s` for
`s ≤ t`. -/
def IsCausal (A : (ℕ → E) → (ℕ → F)) : Prop :=
  ∀ x y t, (∀ s ≤ t, x s = y s) → A x t = A y t

/-- Definitional unfolding of `IsCausal`. -/
theorem isCausal_def (A : (ℕ → E) → (ℕ → F)) :
    IsCausal A = ∀ x y t, (∀ s ≤ t, x s = y s) → A x t = A y t := rfl

/-- Characterization of `IsCausal`. -/
@[simp, grind =]
lemma isCausal_iff (A : (ℕ → E) → (ℕ → F)) :
    IsCausal A ↔ ∀ x y t, (∀ s ≤ t, x s = y s) → A x t = A y t := Iff.rfl

/-- Prefix characterization of `IsCausal`: `A` is causal if and only if `seqPrefix x t =
seqPrefix y t` implies `A x t = A y t`. -/
theorem isCausal_iff_seqPrefix (A : (ℕ → E) → (ℕ → F)) :
    IsCausal A ↔ ∀ x y t, seqPrefix x t = seqPrefix y t → A x t = A y t := by
  simp only [isCausal_iff, seqPrefix_eq_iff]

/-- An operator `A : (ℕ → E) → (ℕ → F)` is *strictly causal* if `A x t` depends only on `x s`
for `s < t`. -/
def IsStrictlyCausal (A : (ℕ → E) → (ℕ → F)) : Prop :=
  ∀ x y t, (∀ s < t, x s = y s) → A x t = A y t

/-- Definitional unfolding of `IsStrictlyCausal`. -/
theorem isStrictlyCausal_def (A : (ℕ → E) → (ℕ → F)) :
    IsStrictlyCausal A = ∀ x y t, (∀ s < t, x s = y s) → A x t = A y t := rfl

/-- Characterization of `IsStrictlyCausal`. -/
@[simp, grind =]
lemma isStrictlyCausal_iff (A : (ℕ → E) → (ℕ → F)) :
    IsStrictlyCausal A ↔ ∀ x y t, (∀ s < t, x s = y s) → A x t = A y t := Iff.rfl

/-- Every strictly causal operator is causal. -/
theorem IsStrictlyCausal.isCausal {A : (ℕ → E) → (ℕ → F)} (hA : IsStrictlyCausal A) :
    IsCausal A :=
  fun x y t hxy ↦ hA x y t fun s hs ↦ hxy s hs.le

/-- A strictly causal operator produces a constant value at `t = 0` independent of its input. -/
theorem isStrictlyCausal_zero_eq {A : (ℕ → E) → (ℕ → F)} (hA : IsStrictlyCausal A)
    (x y : ℕ → E) :
    A x 0 = A y 0 :=
  hA x y 0 fun s hs ↦ (Nat.not_lt_zero s hs).elim

/-- An operator `A : (ℕ → E) → (ℕ → F)` is strictly causal if and only if `A x t` coincides with
`A` applied to `x` zero-padded from time `t` onward. -/
theorem isStrictlyCausal_iff_zero_head [Zero E] (A : (ℕ → E) → (ℕ → F)) :
    IsStrictlyCausal A ↔ ∀ x t, A x t = A (fun s ↦ if s < t then x s else 0) t := by
  refine ⟨fun hA x t ↦ hA x _ t fun s hs ↦ ?_, fun h x y t hxy ↦ ?_⟩
  · split_ifs
    rfl
  · have hzero : (fun s ↦ if s < t then x s else 0) = (fun s ↦ if s < t then y s else 0) := by
      ext s
      split_ifs with hs
      · exact hxy s hs
      · rfl
    rw [h x t, h y t, hzero]

/-- Composition of two causal operators is causal. -/
theorem IsCausal.comp {B : (ℕ → F) → (ℕ → G)} {A : (ℕ → E) → (ℕ → F)}
    (hB : IsCausal B) (hA : IsCausal A) :
    IsCausal (B ∘ A) :=
  fun x y t hxy ↦ hB (A x) (A y) t fun s hs ↦ hA x y s fun r hr ↦ hxy r (hr.trans hs)

/-- Composition of a strictly causal operator with a causal operator is strictly causal. -/
theorem IsStrictlyCausal.comp_causal {B : (ℕ → F) → (ℕ → G)} {A : (ℕ → E) → (ℕ → F)}
    (hB : IsStrictlyCausal B) (hA : IsCausal A) :
    IsStrictlyCausal (B ∘ A) :=
  fun x y t hxy ↦ hB (A x) (A y) t fun s hs ↦ hA x y s fun r hr ↦ hxy r (hr.trans_lt hs)

/-- Composition of a causal operator with a strictly causal operator is strictly causal. -/
theorem IsCausal.comp_strictlyCausal {B : (ℕ → F) → (ℕ → G)} {A : (ℕ → E) → (ℕ → F)}
    (hB : IsCausal B) (hA : IsStrictlyCausal A) :
    IsStrictlyCausal (B ∘ A) :=
  fun x y t hxy ↦ hB (A x) (A y) t fun s hs ↦ hA x y s fun r hr ↦ hxy r (hr.trans_le hs)

end Causality

/-! ### 4. $\mathcal{L}_p$-stability, $\mathcal{L}_p$-gain, and incremental $\mathcal{L}_p$-gain -/

section LpStabilityAndGain

variable {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]

/-- An operator `A : (ℕ → E) → (ℕ → F)` is *$\mathcal{L}_p$-stable* (`IsLpStable p A`) if it is
causal and maps every `Memℓp _ (ENNReal.ofReal p)` sequence into `Memℓp _ (ENNReal.ofReal p)`. -/
def IsLpStable (p : ℝ) (A : (ℕ → E) → (ℕ → F)) : Prop :=
  IsCausal A ∧ ∀ x, Memℓp x (ENNReal.ofReal p) → Memℓp (A x) (ENNReal.ofReal p)

/-- Definitional unfolding of `IsLpStable`. -/
theorem isLpStable_def (p : ℝ) (A : (ℕ → E) → (ℕ → F)) :
    IsLpStable p A =
      (IsCausal A ∧ ∀ x, Memℓp x (ENNReal.ofReal p) → Memℓp (A x) (ENNReal.ofReal p)) := rfl

/-- Characterization of `IsLpStable`. -/
@[simp, grind =]
lemma isLpStable_iff (p : ℝ) (A : (ℕ → E) → (ℕ → F)) :
    IsLpStable p A ↔
      (IsCausal A ∧ ∀ x, Memℓp x (ENNReal.ofReal p) → Memℓp (A x) (ENNReal.ofReal p)) := Iff.rfl

/-- An operator `A : (ℕ → E) → (ℕ → F)` has *$\mathcal{L}_p$-gain* `γ ≥ 0` if it is causal and
satisfies `lpNorm p (A x) ≤ γ * lpNorm p x` for all `Memℓp x (ENNReal.ofReal p)`. -/
def HasLpGain (p : ℝ) (A : (ℕ → E) → (ℕ → F)) (γ : ℝ) : Prop :=
  IsCausal A ∧ 0 ≤ γ ∧
    ∀ x, Memℓp x (ENNReal.ofReal p) →
      Memℓp (A x) (ENNReal.ofReal p) ∧ lpNorm p (A x) ≤ γ * lpNorm p x

/-- Definitional unfolding of `HasLpGain`. -/
theorem hasLpGain_def (p : ℝ) (A : (ℕ → E) → (ℕ → F)) (γ : ℝ) :
    HasLpGain p A γ =
      (IsCausal A ∧ 0 ≤ γ ∧
        ∀ x, Memℓp x (ENNReal.ofReal p) →
          Memℓp (A x) (ENNReal.ofReal p) ∧ lpNorm p (A x) ≤ γ * lpNorm p x) := rfl

/-- Characterization of `HasLpGain`. -/
@[simp, grind =]
lemma hasLpGain_iff (p : ℝ) (A : (ℕ → E) → (ℕ → F)) (γ : ℝ) :
    HasLpGain p A γ ↔
      (IsCausal A ∧ 0 ≤ γ ∧
        ∀ x, Memℓp x (ENNReal.ofReal p) →
          Memℓp (A x) (ENNReal.ofReal p) ∧ lpNorm p (A x) ≤ γ * lpNorm p x) := Iff.rfl

/-- An operator `A : (ℕ → E) → (ℕ → F)` has *incremental $\mathcal{L}_p$-gain* `γ ≥ 0` if it is
causal and satisfies `lpNorm p (A x - A y) ≤ γ * lpNorm p (x - y)` on `Memℓp` pairs. -/
def HasIncrementalLpGain (p : ℝ) (A : (ℕ → E) → (ℕ → F)) (γ : ℝ) : Prop :=
  IsCausal A ∧ 0 ≤ γ ∧
    ∀ x y, Memℓp x (ENNReal.ofReal p) → Memℓp y (ENNReal.ofReal p) →
      Memℓp (fun t ↦ A x t - A y t) (ENNReal.ofReal p) ∧
        lpNorm p (fun t ↦ A x t - A y t) ≤ γ * lpNorm p (fun t ↦ x t - y t)

/-- Definitional unfolding of `HasIncrementalLpGain`. -/
theorem hasIncrementalLpGain_def (p : ℝ) (A : (ℕ → E) → (ℕ → F)) (γ : ℝ) :
    HasIncrementalLpGain p A γ =
      (IsCausal A ∧ 0 ≤ γ ∧
        ∀ x y, Memℓp x (ENNReal.ofReal p) → Memℓp y (ENNReal.ofReal p) →
          Memℓp (fun t ↦ A x t - A y t) (ENNReal.ofReal p) ∧
            lpNorm p (fun t ↦ A x t - A y t) ≤ γ * lpNorm p (fun t ↦ x t - y t)) := rfl

/-- Characterization of `HasIncrementalLpGain`. -/
@[simp, grind =]
lemma hasIncrementalLpGain_iff (p : ℝ) (A : (ℕ → E) → (ℕ → F)) (γ : ℝ) :
    HasIncrementalLpGain p A γ ↔
      (IsCausal A ∧ 0 ≤ γ ∧
        ∀ x y, Memℓp x (ENNReal.ofReal p) → Memℓp y (ENNReal.ofReal p) →
          Memℓp (fun t ↦ A x t - A y t) (ENNReal.ofReal p) ∧
            lpNorm p (fun t ↦ A x t - A y t) ≤ γ * lpNorm p (fun t ↦ x t - y t)) := Iff.rfl

/-- Every operator with finite $\mathcal{L}_p$-gain is $\mathcal{L}_p$-stable. -/
theorem HasLpGain.isLpStable {p : ℝ} {A : (ℕ → E) → (ℕ → F)} {γ : ℝ}
    (hA : HasLpGain p A γ) :
    IsLpStable p A :=
  ⟨hA.1, fun x hx ↦ (hA.2.2 x hx).1⟩

/-- An operator with incremental $\mathcal{L}_p$-gain `γ` that maps `0` to `0` has
$\mathcal{L}_p$-gain `γ`. -/
theorem HasIncrementalLpGain.hasLpGain_of_map_zero {p : ℝ} {A : (ℕ → E) → (ℕ → F)} {γ : ℝ}
    (hA : HasIncrementalLpGain p A γ) (h0 : A 0 = 0) :
    HasLpGain p A γ :=
  ⟨hA.1, hA.2.1, fun x hx ↦ by simpa [h0] using hA.2.2 x 0 hx zero_memℓp⟩

/-- Composition of operators with $\mathcal{L}_p$-gains `γB` and `γA` has $\mathcal{L}_p$-gain
`γB * γA`. -/
theorem HasLpGain.comp {p : ℝ} {B : (ℕ → F) → (ℕ → G)} {A : (ℕ → E) → (ℕ → F)} {γB γA : ℝ}
    (hB : HasLpGain p B γB) (hA : HasLpGain p A γA) :
    HasLpGain p (B ∘ A) (γB * γA) := by
  refine ⟨hB.1.comp hA.1, mul_nonneg hB.2.1 hA.2.1, fun x hx ↦ ?_⟩
  obtain ⟨hAx, hleA⟩ := hA.2.2 x hx
  obtain ⟨hBAx, hleB⟩ := hB.2.2 (A x) hAx
  refine ⟨hBAx, hleB.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hleA hB.2.1

private lemma memℓp_trunc {H : Type*} [NormedAddCommGroup H]
    (q : ℝ≥0∞) (N : ℕ) (f : ℕ → H) :
    Memℓp (fun t ↦ if t ≤ N then f t else 0) q := by
  refine (memℓp_zero ((Finset.range (N + 1)).finite_toSet.subset fun t ht ↦ ?_)).of_exponent_ge
    bot_le
  simp only [Set.mem_ofPred_eq, ne_eq, ite_eq_right_iff, not_forall] at ht
  exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le ht.1))

/-- Composition of operators with incremental $\mathcal{L}_p$-gains `γB` and `γA` has incremental
$\mathcal{L}_p$-gain `γB * γA` for `0 < p`. -/
theorem HasIncrementalLpGain.comp {p : ℝ} (hp : 0 < p)
    {B : (ℕ → F) → (ℕ → G)} {A : (ℕ → E) → (ℕ → F)} {γB γA : ℝ}
    (hB : HasIncrementalLpGain p B γB) (hA : HasIncrementalLpGain p A γA) :
    HasIncrementalLpGain p (B ∘ A) (γB * γA) := by
  refine ⟨hB.1.comp hA.1, mul_nonneg hB.2.1 hA.2.1, fun x y hx hy ↦ ?_⟩
  obtain ⟨hzMem, hzNorm⟩ := hA.2.2 x y hx hy
  have hzSum : Summable (fun t : ℕ ↦ ‖A x t - A y t‖ ^ p) :=
    (memℓp_iff_summable_rpow hp _).mp hzMem
  let w : ℕ → G := fun t ↦ B (A x) t - B (A y) t
  let C : ℝ := γB * lpNorm p (fun t ↦ A x t - A y t)
  have hC_nonneg : 0 ≤ C := mul_nonneg hB.2.1 (lpNorm_nonneg _ _)
  have hFin : ∀ s : Finset ℕ, ∑ t ∈ s, ‖w t‖ ^ p ≤ C ^ p := by
    intro s
    let N : ℕ := s.sup id
    let u : ℕ → F := fun t ↦ if t ≤ N then A x t else 0
    let v : ℕ → F := fun t ↦ if t ≤ N then A y t else 0
    have hu : Memℓp u (ENNReal.ofReal p) := memℓp_trunc (ENNReal.ofReal p) N (A x)
    have hv : Memℓp v (ENNReal.ofReal p) := memℓp_trunc (ENNReal.ofReal p) N (A y)
    have huvSum : Summable (fun t : ℕ ↦ ‖u t - v t‖ ^ p) :=
      (memℓp_iff_summable_rpow hp _).mp (hu.sub hv)
    obtain ⟨hwuvMem, hwuvNorm⟩ := hB.2.2 u v hu hv
    have hwuvSum : Summable (fun t : ℕ ↦ ‖B u t - B v t‖ ^ p) :=
      (memℓp_iff_summable_rpow hp _).mp hwuvMem
    have hEq : ∀ t ∈ s, ‖w t‖ ^ p = ‖B u t - B v t‖ ^ p := by
      intro t ht
      have htN : t ≤ N := Finset.le_sup (f := id) ht
      have hBu : B u t = B (A x) t := hB.1 u (A x) t fun τ hτ ↦ ite_eq_left (hτ.trans htN)
      have hBv : B v t = B (A y) t := hB.1 v (A y) t fun τ hτ ↦ ite_eq_left (hτ.trans htN)
      simp only [w, hBu, hBv]
    calc
      ∑ t ∈ s, ‖w t‖ ^ p
        = ∑ t ∈ s, ‖B u t - B v t‖ ^ p := Finset.sum_congr rfl hEq
      _ ≤ ∑' t : ℕ, ‖B u t - B v t‖ ^ p :=
        hwuvSum.sum_le_tsum s fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
      _ = (lpNorm p (fun t ↦ B u t - B v t)) ^ p := (lpNorm_rpow_eq_tsum hp _).symm
      _ ≤ (γB * lpNorm p (fun t ↦ u t - v t)) ^ p :=
        Real.rpow_le_rpow (lpNorm_nonneg _ _) hwuvNorm hp.le
      _ = γB ^ p * (lpNorm p (fun t ↦ u t - v t)) ^ p :=
        Real.mul_rpow hB.2.1 (lpNorm_nonneg _ _)
      _ = γB ^ p * ∑' t : ℕ, ‖u t - v t‖ ^ p := by rw [lpNorm_rpow_eq_tsum hp _]
      _ ≤ γB ^ p * ∑' t : ℕ, ‖A x t - A y t‖ ^ p := by
        refine mul_le_mul_of_nonneg_left (huvSum.tsum_le_tsum (fun t ↦ ?_) hzSum)
          (Real.rpow_nonneg hB.2.1 p)
        by_cases ht : t ≤ N
        · simp [u, v, ht]
        · simp [u, v, ht, Real.zero_rpow hp.ne', Real.rpow_nonneg (norm_nonneg _) p]
      _ = γB ^ p * (lpNorm p (fun t ↦ A x t - A y t)) ^ p := by rw [lpNorm_rpow_eq_tsum hp _]
      _ = C ^ p := (Real.mul_rpow hB.2.1 (lpNorm_nonneg _ _)).symm
  have hwMem : Memℓp w (ENNReal.ofReal p) :=
    memℓp_gen' fun s ↦ by simpa [ENNReal.toReal_ofReal hp.le] using hFin s
  refine ⟨hwMem, ?_⟩
  have hwSum : Summable (fun t : ℕ ↦ ‖w t‖ ^ p) := (memℓp_iff_summable_rpow hp w).mp hwMem
  have hrpow : (lpNorm p w) ^ p ≤ C ^ p := by
    rw [lpNorm_rpow_eq_tsum hp w]
    exact hwSum.tsum_le_of_sum_le hFin
  have hleC : lpNorm p w ≤ C := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (lpNorm_nonneg p w) p) hrpow
      (one_div_nonneg.mpr hp.le)
    rwa [← Real.rpow_mul (lpNorm_nonneg p w), mul_one_div_cancel hp.ne', Real.rpow_one,
      ← Real.rpow_mul hC_nonneg, mul_one_div_cancel hp.ne', Real.rpow_one] at hpow
  refine hleC.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hzNorm hB.2.1

/-- If `M : w ↦ u` is `IsLpStable p` and `Φ : (u, w) ↦ x` is `IsLpStable p`, then
`w ↦ (x w, u w)` is `IsLpStable p` with respect to the product `Prod` norm. -/
theorem IsLpStable.prod_pair
    {W U X : Type*} [NormedAddCommGroup W] [NormedAddCommGroup U] [NormedAddCommGroup X]
    {p : ℝ} {Φ : (ℕ → U × W) → (ℕ → X)} {M : (ℕ → W) → (ℕ → U)}
    (hΦ : IsLpStable p Φ) (hM : IsLpStable p M) :
    IsLpStable p (fun w t ↦ (Φ (fun s ↦ (M w s, w s)) t, M w t)) := by
  refine ⟨fun w₁ w₂ t hw ↦ ?_, fun w hw ↦ ?_⟩
  · have hMu : ∀ s ≤ t, (M w₁ s, w₁ s) = (M w₂ s, w₂ s) := fun s hs ↦
      Prod.ext (hM.1 w₁ w₂ s fun r hr ↦ hw r (hr.trans hs)) (hw s hs)
    exact Prod.ext (hΦ.1 _ _ t hMu) (hM.1 w₁ w₂ t hw)
  · have hu : Memℓp (M w) (ENNReal.ofReal p) := hM.2 w hw
    have huw : Memℓp (fun s ↦ (M w s, w s)) (ENNReal.ofReal p) := memℓp_prod hu hw
    exact memℓp_prod (hΦ.2 _ huw) hu

end LpStabilityAndGain

end Papers.arxiv_2512_18540
