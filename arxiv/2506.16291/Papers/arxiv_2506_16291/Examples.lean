module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lulu Fang, Carlos Gustavo Moreira, Zhichao
   Wang, Yiwei Zhang, "On fast Lyapunov spectra for Markov-Rényi maps", arXiv:2506.16291v1,
   https://arxiv.org/abs/2506.16291v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_16291.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Concrete Markov-Rényi Map Examples and Full-Interval Counterexample

Concrete Markov-Rényi maps illustrating the uniformly expanding and parabolic regimes, together
with a counterexample showing that the `α = 0` claims require the full-interval hypothesis
`IsFullInterval` (`(0, 1) ⊆ I^*`, equivalently `∑' n, |I_n| = 1`).

## Main declarations

* `gaussFun`, `gaussMap`: the Gauss map $G(x) = 1/x - \lfloor 1/x \rfloor$ on $(0, 1]$ with
  $G(0) = 0$, branches $I_n = (1/(n+1), 1/n)$, and parameter $\gamma = 2$.
* `gaussMap_gamma`, `gaussMap_isFullInterval`, `gaussMap_isUniformlyExpanding`,
  `gaussMap_no_parabolic`: the Gauss map has $\gamma = 2$, covers $(0, 1)$, is uniformly expanding,
  and has no parabolic fixed points.
* `renyiFun`, `renyiMap`: the Rényi map $R(x) = 1/(1-x) - \lfloor 1/(1-x) \rfloor$ on $[0, 1)$ with
  $R(1) = 0$, branches $I_n = ((n-1)/n, n/(n+1))$, and parameter $\gamma = 2$.
* `renyiMap_gamma`, `renyiMap_isFullInterval`, `renyiMap_parabolic_zero`,
  `renyiMap_not_uniformlyExpanding`: the Rényi map has $\gamma = 2$, covers $(0, 1)$, has a
  parabolic fixed point at $0$, and is not uniformly expanding.
* `tenthFun`, `tenthMap`: a piecewise affine Markov-Rényi map on $(0, 1/10]$ with branches
  $I_n = (1/(10(n+1)), 1/(10n))$, total length $1/10 < 1$, and parameter $\gamma = 2$.
* `tenthMap_not_isFullInterval`, `tenthMap_tsum_len`, `tenthMap_dimH_repeller_le`,
  `tenthMap_dimH_repeller_lt_one`, `tenthMap_volume_repeller_eq_zero`, `tenthMap_refutes_case0`:
  disproof of the `α = 0` Lebesgue measure and full-dimension assertions without `IsFullInterval`.

## Source correspondence

* Section 1.2, Example 1.3 (The Gauss map): `gaussFun`, `gaussMap`, `gaussMap_gamma`,
  `gaussMap_isFullInterval`, `gaussMap_isUniformlyExpanding`, `gaussMap_no_parabolic`.
* Section 1.2, Example 1.4 (The Rényi map): `renyiFun`, `renyiMap`, `renyiMap_gamma`,
  `renyiMap_isFullInterval`, `renyiMap_parabolic_zero`, `renyiMap_not_uniformlyExpanding`.
* Definition 1.1 and `α = 0` cases of Theorems A and B:
  `tenthFun`, `tenthMap`, `tenthMap_refutes_case0`.

## Formalization notes

Definition 1.1 in `arXiv:2506.16291v1` omits the full-interval hypothesis
$\sum_{n \in \mathbb N} |I_n| = 1$. The map `tenthMap` satisfies every clause of Definition 1.1
with $\sum_{n \in \mathbb N} |I_n| = 1/10$, yet its invariant repeller satisfies
$\dim_{\mathrm{H}}(\Lambda) \le 3/4 < 1$ and $\mathcal{L}(\Lambda) = 0$, refuting the
unconditional $\alpha = 0$ conclusions of Theorems A and B for every scaling function $\psi$.
-/

@[expose] public section

namespace Papers.arxiv_2506_16291

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

/-! ### Shared interval-partition helpers -/

private lemma adj_of_right_succ_eq_left {l r : ℕ+ → ℝ}
    (hlt : ∀ n : ℕ+, l n < r n) (heq : ∀ n : ℕ+, r (n + 1) = l n) (n : ℕ+) :
    ∃! x : ℝ, x ∈ frontier (Ioo (l n) (r n)) ∩ frontier (Ioo (l (n + 1)) (r (n + 1))) := by
  refine ⟨l n, ?_, ?_⟩
  · rw [frontier_Ioo (hlt n), frontier_Ioo (hlt (n + 1)), heq n]
    exact ⟨Or.inl rfl, Or.inr rfl⟩
  · intro y hy
    rw [frontier_Ioo (hlt n), frontier_Ioo (hlt (n + 1)), heq n] at hy
    simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff] at hy
    rcases hy with ⟨hy1 | hy1, hy2 | hy2⟩ <;> linarith [hlt n, hlt (n + 1), heq n]

private lemma adj_of_left_succ_eq_right {l r : ℕ+ → ℝ}
    (hlt : ∀ n : ℕ+, l n < r n) (heq : ∀ n : ℕ+, l (n + 1) = r n) (n : ℕ+) :
    ∃! x : ℝ, x ∈ frontier (Ioo (l n) (r n)) ∩ frontier (Ioo (l (n + 1)) (r (n + 1))) := by
  refine ⟨r n, ?_, ?_⟩
  · rw [frontier_Ioo (hlt n), frontier_Ioo (hlt (n + 1)), heq n]
    exact ⟨Or.inr rfl, Or.inl rfl⟩
  · intro y hy
    rw [frontier_Ioo (hlt n), frontier_Ioo (hlt (n + 1)), heq n] at hy
    simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff] at hy
    rcases hy with ⟨hy1 | hy1, hy2 | hy2⟩ <;> linarith [hlt n, hlt (n + 1), heq n]

private lemma mem_reciprocal_Icc {c x : ℝ} (hc : 0 < c) (hx0 : 0 < x) (hx1 : x ≤ 1 / c) :
    ∃ n : ℕ+, x ∈ Icc (1 / (c * (((n : ℕ) : ℝ) + 1))) (1 / (c * ((n : ℕ) : ℝ))) := by
  have hcx : 0 < c * x := mul_pos hc hx0
  have hge1 : (1 : ℝ) ≤ 1 / (c * x) := by
    rw [le_div_iff₀ hcx]
    have := (le_div_iff₀ hc).mp hx1
    linarith
  have hfl_ge : (1 : ℤ) ≤ ⌊1 / (c * x)⌋ := Int.le_floor.mpr (by exact_mod_cast hge1)
  let n : ℕ+ := ⟨Int.toNat ⌊1 / (c * x)⌋, by omega⟩
  have hn_cast : ((n : ℕ) : ℝ) = (⌊1 / (c * x)⌋ : ℝ) := by
    have htoNat : (Int.toNat ⌊1 / (c * x)⌋ : ℤ) = ⌊1 / (c * x)⌋ := Int.toNat_of_nonneg (by omega)
    exact_mod_cast htoNat
  refine ⟨n, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    have hlt : 1 / (c * x) < ((n : ℕ) : ℝ) + 1 := by
      rw [hn_cast]; exact Int.lt_floor_add_one (1 / (c * x))
    have := (div_lt_iff₀ hcx).mp hlt
    linarith
  · rw [le_div_iff₀ (by positivity)]
    have hle : ((n : ℕ) : ℝ) ≤ 1 / (c * x) := by
      rw [hn_cast]; exact Int.floor_le (1 / (c * x))
    have := (le_div_iff₀ hcx).mp hle
    linarith

private lemma pairwise_disjoint_reciprocal_Ico {c : ℝ} (hc : 0 < c) :
    Pairwise fun m n : ℕ+ ↦
      Disjoint (Ico (1 / (c * (((m : ℕ) : ℝ) + 1))) (1 / (c * ((m : ℕ) : ℝ))))
        (Ico (1 / (c * (((n : ℕ) : ℝ) + 1))) (1 / (c * ((n : ℕ) : ℝ)))) := by
  have hlt : ∀ {a b : ℕ+}, a < b →
      Disjoint (Ico (1 / (c * (((a : ℕ) : ℝ) + 1))) (1 / (c * ((a : ℕ) : ℝ))))
        (Ico (1 / (c * (((b : ℕ) : ℝ) + 1))) (1 / (c * ((b : ℕ) : ℝ)))) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro x hxa hxb
    have h1 : (((a : ℕ) : ℝ) + 1) ≤ ((b : ℕ) : ℝ) := by
      have : (a : ℕ) + 1 ≤ (b : ℕ) := hab
      exact_mod_cast this
    have hle : 1 / (c * ((b : ℕ) : ℝ)) ≤ 1 / (c * (((a : ℕ) : ℝ) + 1)) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left h1 hc.le)
    linarith [hxa.1, hxb.2]
  intro m n hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hlt h
  · exact (hlt h).symm

/-! ### Example: The Gauss map -/

/-- The Gauss map `G : ℝ → ℝ`, given by `G(0) = 0` and `G(x) = 1 / x - ⌊1 / x⌋` for `x ≠ 0`. -/
noncomputable def gaussFun (x : ℝ) : ℝ :=
  if x = 0 then 0 else 1 / x - (⌊1 / x⌋ : ℝ)

lemma gaussFun_def (x : ℝ) :
    gaussFun x = if x = 0 then 0 else 1 / x - (⌊1 / x⌋ : ℝ) := rfl

@[simp]
lemma gaussFun_zero : gaussFun 0 = 0 := by
  simp [gaussFun]

/-- Evaluation formula for `gaussFun` away from `0`. -/
lemma gaussFun_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    gaussFun x = 1 / x - (⌊1 / x⌋ : ℝ) := by
  simp [gaussFun, hx]

private noncomputable def gaussL (n : ℕ+) : ℝ := 1 / (((n : ℕ) : ℝ) + 1)
private noncomputable def gaussR (n : ℕ+) : ℝ := 1 / ((n : ℕ) : ℝ)
private noncomputable def gaussBranchExt (n : ℕ+) (x : ℝ) : ℝ := 1 / x - ((n : ℕ) : ℝ)

private lemma gauss_hbounds (n : ℕ+) :
    0 ≤ gaussL n ∧ gaussL n < gaussR n ∧ gaussR n ≤ 1 := by
  have hn : (1 : ℝ) ≤ ((n : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt n.pos
  refine ⟨by dsimp [gaussL]; positivity, ?_, ?_⟩
  · exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
  · exact div_le_one_of_le₀ hn (by linarith)

private lemma gauss_hdisj :
    Pairwise fun m n : ℕ+ ↦
      Disjoint (Ioo (gaussL m) (gaussR m)) (Ioo (gaussL n) (gaussR n)) := by
  intro m n hne
  have hd := (pairwise_disjoint_reciprocal_Ico (c := 1) one_pos) hne
  simpa only [one_mul, gaussL, gaussR] using hd.mono Ioo_subset_Ico_self Ioo_subset_Ico_self

private lemma gauss_hmaps :
    MapsTo gaussFun (⋃ n : ℕ+, Icc (gaussL n) (gaussR n)) (Icc (0 : ℝ) 1) := by
  intro x hx
  obtain ⟨n, hxn⟩ := mem_iUnion.mp hx
  have hpos : (0 : ℝ) < x := lt_of_lt_of_le (by dsimp [gaussL]; positivity) hxn.1
  rw [gaussFun_of_ne_zero hpos.ne']
  exact ⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one (1 / x)]⟩

private lemma gauss_hext_eq (n : ℕ+) :
    EqOn gaussFun (gaussBranchExt n) (Ioo (gaussL n) (gaussR n)) := by
  intro x hx
  have hnpos : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  have hxpos : (0 : ℝ) < x := lt_trans (by dsimp [gaussL]; positivity) hx.1
  have hlt1 : ((n : ℕ) : ℝ) < 1 / x := by
    rw [lt_div_iff₀ hxpos]
    linarith [(lt_div_iff₀ hnpos).mp (show x < 1 / ((n : ℕ) : ℝ) from hx.2)]
  have hlt2 : 1 / x < ((n : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hxpos]
    linarith [(div_lt_iff₀ (by linarith : (0 : ℝ) < ((n : ℕ) : ℝ) + 1)).mp
      (show 1 / (((n : ℕ) : ℝ) + 1) < x from hx.1)]
  have hfl : ⌊1 / x⌋ = ((n : ℕ) : ℤ) :=
    Int.floor_eq_iff.mpr ⟨by exact_mod_cast hlt1.le, by exact_mod_cast hlt2⟩
  rw [gaussFun_of_ne_zero hxpos.ne', hfl]
  simp [gaussBranchExt]

private lemma gaussBranchExt_hasDerivAt (n : ℕ+) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (gaussBranchExt n) (-1 / x ^ 2) x := by
  have hinv : HasDerivAt (fun t : ℝ ↦ 1 / t) (-(x ^ 2)⁻¹) x := by
    simpa only [one_div] using hasDerivAt_inv hx
  have hsub := hinv.sub (hasDerivAt_const x ((n : ℕ) : ℝ))
  have hfun : (fun t : ℝ ↦ 1 / t) - (fun _ ↦ ((n : ℕ) : ℝ)) = gaussBranchExt n := rfl
  rw [hfun] at hsub
  convert hsub using 1
  ring

private lemma gaussBranchExt_deriv (n : ℕ+) {x : ℝ} (hx : x ≠ 0) :
    deriv (gaussBranchExt n) x = -1 / x ^ 2 :=
  (gaussBranchExt_hasDerivAt n hx).deriv

private lemma gauss_hext_c1 (n : ℕ+) :
    ContDiffOn ℝ 1 (gaussBranchExt n) (Ioi (0 : ℝ)) := by
  have h1 : ContDiffOn ℝ 1 (fun t : ℝ ↦ t⁻¹) (Ioi (0 : ℝ)) :=
    contDiffOn_id.inv fun x hx ↦ ne_of_gt hx
  have hfun : gaussBranchExt n = fun t : ℝ ↦ t⁻¹ - ((n : ℕ) : ℝ) := by
    ext t; simp [gaussBranchExt, one_div]
  rw [hfun]
  exact h1.sub contDiffOn_const

private lemma gauss_hext_inj (n : ℕ+) : InjOn (gaussBranchExt n) (Ioi (0 : ℝ)) := by
  intro x _ y _ hxy
  dsimp [gaussBranchExt] at hxy
  exact inv_injective (by simpa only [one_div] using (show 1 / x = 1 / y by linarith))

private lemma gauss_hasDerivAt_of_mem_interval {n : ℕ+} {x : ℝ}
    (hx : x ∈ Ioo (gaussL n) (gaussR n)) :
    HasDerivAt gaussFun (-1 / x ^ 2) x := by
  have hxpos : (0 : ℝ) < x := lt_trans (by dsimp [gaussL]; positivity) hx.1
  have hev : gaussFun =ᶠ[𝓝 x] gaussBranchExt n :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) (gauss_hext_eq n)
  exact (gaussBranchExt_hasDerivAt n hxpos.ne').congr_of_eventuallyEq hev

private lemma gauss_hexp :
    ∃ (p : ℝ) (m : ℕ), 1 ≤ m ∧
      p ∈ (⋃ n : ℕ+, Icc (gaussL n) (gaussR n)) ∧
      gaussFun p = p ∧
      (∃ n : ℕ+, p ∈ Icc (gaussL n) (gaussR n) ∧ gaussBranchExt n p = p ∧
        1 ≤ |deriv (gaussBranchExt n) p|) ∧
      ∀ x : ℝ, (∀ k < m, (gaussFun^[k]) x ∈ ⋃ n : ℕ+, Ioo (gaussL n) (gaussR n)) →
        x ≠ p → 1 < |deriv (gaussFun^[m]) x| := by
  let p : ℝ := (Real.sqrt 5 - 1) / 2
  have hsq5_gt : (2 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by positivity)).mpr (by norm_num)
  have hsq5_lt : Real.sqrt 5 < 3 := (Real.sqrt_lt' (by positivity)).mpr (by norm_num)
  have hp_mem : p ∈ Ioo (gaussL 1) (gaussR 1) := by
    dsimp [p, gaussL, gaussR]; constructor <;> linarith
  have hp_pos : (0 : ℝ) < p := by dsimp [p]; linarith
  have hp_lt1 : p < 1 := by dsimp [p]; linarith
  have hp_ext_fix : gaussBranchExt 1 p = p := by
    dsimp [gaussBranchExt]
    have hmul : p * (p + 1) = 1 := by
      dsimp [p]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
    have hdiv : 1 / p = p + 1 := (div_eq_iff hp_pos.ne').mpr (by linarith)
    linarith
  have hp_fix : gaussFun p = p := (gauss_hext_eq 1 hp_mem).trans hp_ext_fix
  refine ⟨p, 1, le_rfl, mem_iUnion.mpr ⟨1, Ioo_subset_Icc_self hp_mem⟩, hp_fix, ?_, ?_⟩
  · refine ⟨1, Ioo_subset_Icc_self hp_mem, hp_ext_fix, ?_⟩
    rw [gaussBranchExt_deriv 1 hp_pos.ne', abs_div, abs_neg, abs_one,
      abs_of_pos (sq_pos_of_pos hp_pos), one_le_div (sq_pos_of_pos hp_pos)]
    nlinarith
  · intro x hx _
    have hx0 : x ∈ ⋃ n : ℕ+, Ioo (gaussL n) (gaussR n) := by
      simpa only [Function.iterate_zero_apply] using hx 0 Nat.zero_lt_one
    obtain ⟨n, hxn⟩ := mem_iUnion.mp hx0
    have hderiv : deriv gaussFun x = -1 / x ^ 2 := (gauss_hasDerivAt_of_mem_interval hxn).deriv
    have hxpos : (0 : ℝ) < x := lt_trans (by dsimp [gaussL]; positivity) hxn.1
    have hxlt1 : x < 1 := lt_of_lt_of_le hxn.2 (gauss_hbounds n).2.2
    simp only [Function.iterate_one, hderiv, abs_div, abs_neg, abs_one,
      abs_of_pos (sq_pos_of_pos hxpos)]
    rw [one_lt_div (sq_pos_of_pos hxpos)]
    nlinarith

private lemma gauss_hfull (n : ℕ+) :
    closure (gaussFun '' Ioo (gaussL n) (gaussR n)) = Icc (0 : ℝ) 1 := by
  have himg : gaussFun '' Ioo (gaussL n) (gaussR n) = Ioo (0 : ℝ) 1 := by
    rw [Set.EqOn.image_eq (gauss_hext_eq n)]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      have hnpos : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
      have hxpos : (0 : ℝ) < x := lt_trans (by dsimp [gaussL]; positivity) hx.1
      have h1 : ((n : ℕ) : ℝ) < 1 / x :=
        (lt_div_iff₀ hxpos).mpr (by linarith [(lt_div_iff₀ hnpos).mp (show x < 1 / _ from hx.2)])
      have h2 : 1 / x < ((n : ℕ) : ℝ) + 1 :=
        (div_lt_iff₀ hxpos).mpr (by
          linarith [(div_lt_iff₀ (by linarith : (0 : ℝ) < ((n : ℕ) : ℝ) + 1)).mp
            (show 1 / _ < x from hx.1)])
      exact ⟨by dsimp [gaussBranchExt]; linarith, by dsimp [gaussBranchExt]; linarith⟩
    · intro y hy
      have hnpos : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
      refine ⟨1 / (y + ((n : ℕ) : ℝ)), ⟨?_, ?_⟩, ?_⟩
      · exact one_div_lt_one_div_of_lt (by linarith [hy.1]) (by linarith [hy.2])
      · exact one_div_lt_one_div_of_lt hnpos (by linarith [hy.1])
      · dsimp [gaussBranchExt]; rw [one_div_one_div]; ring
  rw [himg, closure_Ioo zero_ne_one]

private lemma gauss_hderiv (n : ℕ+) (x : ℝ) (hx : x ∈ Icc (gaussL n) (gaussR n)) :
    (4 : ℝ)⁻¹ * ((n : ℕ) : ℝ) ^ (2 : ℝ) ≤ |deriv (gaussBranchExt n) x| ∧
    |deriv (gaussBranchExt n) x| ≤ 4 * ((n : ℕ) : ℝ) ^ (2 : ℝ) := by
  have hn1 : (1 : ℝ) ≤ ((n : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt n.pos
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (by dsimp [gaussL]; positivity) hx.1
  rw [gaussBranchExt_deriv n hxpos.ne', abs_div, abs_neg, abs_one,
    abs_of_pos (sq_pos_of_pos hxpos), Real.rpow_two]
  have hlow : ((n : ℕ) : ℝ) ≤ 1 / x := by
    rw [le_div_iff₀ hxpos]
    have := (le_div_iff₀ (by linarith : (0 : ℝ) < ((n : ℕ) : ℝ))).mp
      (show x ≤ 1 / ((n : ℕ) : ℝ) from hx.2)
    linarith
  have hhi : 1 / x ≤ ((n : ℕ) : ℝ) + 1 := by
    rw [div_le_iff₀ hxpos]
    have := (div_le_iff₀ (by linarith : (0 : ℝ) < ((n : ℕ) : ℝ) + 1)).mp
      (show 1 / (((n : ℕ) : ℝ) + 1) ≤ x from hx.1)
    linarith
  have hsq : 1 / x ^ 2 = (1 / x) ^ 2 := by ring
  rw [hsq]
  constructor <;> nlinarith

/-- The Gauss map bundled as a `MarkovRenyiMap` with branches `I_n = (1/(n+1), 1/n)` and
growth exponent `γ = 2`. -/
noncomputable def gaussMap : MarkovRenyiMap where
  l := fun n ↦ 1 / (((n : ℕ) : ℝ) + 1)
  r := fun n ↦ 1 / ((n : ℕ) : ℝ)
  hbounds := by exact gauss_hbounds
  hdisj := by exact gauss_hdisj
  toFun := gaussFun
  hmaps := by exact gauss_hmaps
  hadj := by
    exact adj_of_right_succ_eq_left (fun n ↦ (gauss_hbounds n).2.1) (fun n ↦ by simp)
  branchExt := fun n x ↦ 1 / x - ((n : ℕ) : ℝ)
  branchNbhd := fun _ ↦ Ioi (0 : ℝ)
  hnbhd_open := fun _ ↦ isOpen_Ioi
  hnbhd_sub := by intro n _ hx; exact lt_of_lt_of_le (by positivity) hx.1
  hext_eq := by exact gauss_hext_eq
  hext_c1 := by exact gauss_hext_c1
  hext_inj := by exact gauss_hext_inj
  hext_deriv_ne := by
    intro n x hx
    change deriv (gaussBranchExt n) x ≠ 0
    rw [gaussBranchExt_deriv n (ne_of_gt hx)]
    exact div_ne_zero (by norm_num) (pow_ne_zero 2 (ne_of_gt hx))
  hexp := by exact gauss_hexp
  hfull := by exact gauss_hfull
  γ := 2
  hγ := by norm_num
  C := 4
  hC := by norm_num
  hderiv := by exact gauss_hderiv

/-- The growth exponent of the Gauss map is `γ = 2`. -/
@[simp]
theorem gaussMap_gamma : gaussMap.γ = 2 := rfl

/-- The Gauss map covers the entire open unit interval `(0, 1)`. -/
theorem gaussMap_isFullInterval : gaussMap.IsFullInterval := by
  intro x hx
  rw [gaussMap.domain_eq_iUnion_Icc, mem_iUnion]
  obtain ⟨n, hn⟩ := mem_reciprocal_Icc (c := 1) one_pos hx.1 (by linarith [hx.2])
  have hn' : x ∈ Icc (1 / (((n : ℕ) : ℝ) + 1)) (1 / ((n : ℕ) : ℝ)) := by
    simpa only [one_mul] using hn
  exact ⟨n, hn'⟩

/-- The Gauss map is uniformly expanding: `|(G^2)'(x)| ≥ 4 > 2` on its 2-step open branch domain.
-/
theorem gaussMap_isUniformlyExpanding : gaussMap.IsUniformlyExpanding := by
  refine ⟨2, 2, by omega, by norm_num, fun x hx ↦ ?_⟩
  have hx0 : x ∈ gaussMap.openUnion := by
    simpa only [Function.iterate_zero_apply] using hx 0 (by omega)
  have hx1 : gaussFun x ∈ gaussMap.openUnion := by
    have h1 := hx 1 (by omega)
    rw [Function.iterate_one] at h1
    exact h1
  obtain ⟨n, hxn⟩ := (gaussMap.mem_openUnion_iff).mp hx0
  obtain ⟨k, hxk⟩ := (gaussMap.mem_openUnion_iff).mp hx1
  have hd0 : HasDerivAt gaussFun (-1 / x ^ 2) x := gauss_hasDerivAt_of_mem_interval hxn
  have hd1 : HasDerivAt gaussFun (-1 / (gaussFun x) ^ 2) (gaussFun x) :=
    gauss_hasDerivAt_of_mem_interval hxk
  have hd2 : HasDerivAt (gaussFun^[2]) ((-1 / (gaussFun x) ^ 2) * (-1 / x ^ 2)) x := by
    have hcomp : gaussFun ∘ gaussFun = gaussFun^[2] := rfl
    rw [← hcomp]
    exact hd1.comp x hd0
  have hxpos : (0 : ℝ) < x := lt_trans (by change (0 : ℝ) < gaussL n; dsimp [gaussL]; positivity)
    hxn.1
  have hgxpos : (0 : ℝ) < gaussFun x :=
    lt_trans (by change (0 : ℝ) < gaussL k; dsimp [gaussL]; positivity) hxk.1
  have hprod : x * gaussFun x < 1 / 2 := by
    by_cases hn1 : n = 1
    · subst hn1
      rw [gauss_hext_eq 1 hxn]
      dsimp [gaussBranchExt]
      simp only [Nat.cast_one]
      have hmul : x * (1 / x - 1) = 1 - x := by field_simp [hxpos.ne']
      rw [hmul]
      have hlow : (1 / 2 : ℝ) < x := by
        have h1 : (1 : ℝ) / (((1 : ℕ+) : ℕ) + 1) < x := hxn.1
        norm_num at h1
        exact h1
      linarith
    · have hn2 : 2 ≤ (n : ℕ) := by
        have hpos := n.pos
        have hne : (n : ℕ) ≠ 1 := fun h ↦ hn1 (PNat.eq h)
        omega
      have hxle : x < 1 / 2 := lt_of_lt_of_le hxn.2
        (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn2))
      have hgxlt1 : gaussFun x < 1 := lt_of_lt_of_le hxk.2 (gauss_hbounds k).2.2
      nlinarith
  have hprod_pos : (0 : ℝ) < x * gaussFun x := mul_pos hxpos hgxpos
  have hderiv_val : deriv (gaussFun^[2]) x = 1 / (x * gaussFun x) ^ 2 := by
    rw [hd2.deriv]
    field_simp [hxpos.ne', hgxpos.ne']
  rw [show gaussMap.toFun = gaussFun from rfl, hderiv_val, abs_of_pos (by positivity),
    le_div_iff₀ (sq_pos_of_pos hprod_pos)]
  nlinarith

/-- The Gauss map has no parabolic fixed points. -/
theorem gaussMap_no_parabolic : ∀ p : ℝ, ¬ gaussMap.IsParabolicFixedPt p := by
  rintro p ⟨_, hfix, n, hmem, _, hderiv⟩
  rw [gaussMap.closure_interval_eq_Icc] at hmem
  have hp_pos : (0 : ℝ) < p :=
    lt_of_lt_of_le (by change (0 : ℝ) < 1 / (((n : ℕ) : ℝ) + 1); positivity) hmem.1
  have hp_le1 : p ≤ 1 := hmem.2.trans (gauss_hbounds n).2.2
  change |deriv (gaussBranchExt n) p| = 1 at hderiv
  rw [gaussBranchExt_deriv n hp_pos.ne', abs_div, abs_neg, abs_one,
    abs_of_pos (sq_pos_of_pos hp_pos), div_eq_one_iff_eq (sq_pos_of_pos hp_pos).ne'] at hderiv
  have hp1 : p = 1 := by nlinarith
  subst hp1
  change gaussFun 1 = 1 at hfix
  rw [gaussFun_of_ne_zero one_ne_zero] at hfix
  norm_num at hfix

/-! ### Example: The Rényi map -/

/-- The Rényi map `R : ℝ → ℝ`, given by `R(1) = 0` and `R(x) = 1 / (1 - x) - ⌊1 / (1 - x)⌋` for
`x ≠ 1`. -/
noncomputable def renyiFun (x : ℝ) : ℝ :=
  if x = 1 then 0 else 1 / (1 - x) - (⌊1 / (1 - x)⌋ : ℝ)

lemma renyiFun_def (x : ℝ) :
    renyiFun x = if x = 1 then 0 else 1 / (1 - x) - (⌊1 / (1 - x)⌋ : ℝ) := rfl

@[simp]
lemma renyiFun_one : renyiFun 1 = 0 := by
  simp [renyiFun]

/-- Evaluation formula for `renyiFun` away from `1`. -/
lemma renyiFun_of_ne_one {x : ℝ} (hx : x ≠ 1) :
    renyiFun x = 1 / (1 - x) - (⌊1 / (1 - x)⌋ : ℝ) := by
  simp [renyiFun, hx]

/-- The Rényi map is obtained from the Gauss map by reflecting `x ↦ 1 - x`. -/
lemma renyiFun_eq_gaussFun_one_sub (x : ℝ) : renyiFun x = gaussFun (1 - x) := by
  by_cases hx : x = 1
  · subst hx; simp
  · rw [renyiFun_of_ne_one hx, gaussFun_of_ne_zero (sub_ne_zero.mpr (Ne.symm hx))]

private noncomputable def renyiL (n : ℕ+) : ℝ := (((n : ℕ) : ℝ) - 1) / ((n : ℕ) : ℝ)
private noncomputable def renyiR (n : ℕ+) : ℝ := ((n : ℕ) : ℝ) / (((n : ℕ) : ℝ) + 1)
private noncomputable def renyiBranchExt (n : ℕ+) (x : ℝ) : ℝ := 1 / (1 - x) - ((n : ℕ) : ℝ)

private lemma one_sub_renyiL (n : ℕ+) : 1 - renyiL n = gaussR n := by
  have hn : ((n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
  dsimp [renyiL, gaussR]; field_simp [hn]; ring

private lemma one_sub_renyiR (n : ℕ+) : 1 - renyiR n = gaussL n := by
  have hn1 : (((n : ℕ) : ℝ) + 1) ≠ 0 := by positivity
  dsimp [renyiR, gaussL]; field_simp [hn1]; ring

private lemma mem_Ioo_renyi_iff (n : ℕ+) (x : ℝ) :
    x ∈ Ioo (renyiL n) (renyiR n) ↔ 1 - x ∈ Ioo (gaussL n) (gaussR n) := by
  rw [← one_sub_renyiR, ← one_sub_renyiL]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma mem_Icc_renyi_iff (n : ℕ+) (x : ℝ) :
    x ∈ Icc (renyiL n) (renyiR n) ↔ 1 - x ∈ Icc (gaussL n) (gaussR n) := by
  rw [← one_sub_renyiR, ← one_sub_renyiL]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma renyi_hbounds (n : ℕ+) :
    0 ≤ renyiL n ∧ renyiL n < renyiR n ∧ renyiR n ≤ 1 := by
  have hb := gauss_hbounds n
  rw [← one_sub_renyiR, ← one_sub_renyiL] at hb
  refine ⟨by linarith [hb.2.2], by linarith [hb.2.1], by linarith [hb.1]⟩

private lemma renyi_hdisj :
    Pairwise fun m n : ℕ+ ↦
      Disjoint (Ioo (renyiL m) (renyiR m)) (Ioo (renyiL n) (renyiR n)) := by
  intro m n hne
  rw [Set.disjoint_left]
  intro x hxm hxn
  exact Set.disjoint_left.mp (gauss_hdisj hne)
    ((mem_Ioo_renyi_iff m x).mp hxm) ((mem_Ioo_renyi_iff n x).mp hxn)

private lemma renyi_hmaps :
    MapsTo renyiFun (⋃ n : ℕ+, Icc (renyiL n) (renyiR n)) (Icc (0 : ℝ) 1) := by
  intro x hx
  obtain ⟨n, hxn⟩ := mem_iUnion.mp hx
  rw [renyiFun_eq_gaussFun_one_sub]
  exact gauss_hmaps (mem_iUnion.mpr ⟨n, (mem_Icc_renyi_iff n x).mp hxn⟩)

private lemma renyi_hext_eq (n : ℕ+) :
    EqOn renyiFun (renyiBranchExt n) (Ioo (renyiL n) (renyiR n)) := by
  intro x hx
  rw [renyiFun_eq_gaussFun_one_sub]
  exact gauss_hext_eq n ((mem_Ioo_renyi_iff n x).mp hx)

private lemma renyiBranchExt_hasDerivAt (n : ℕ+) {x : ℝ} (hx : x ≠ 1) :
    HasDerivAt (renyiBranchExt n) (1 / (1 - x) ^ 2) x := by
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have hsub0 := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
  have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
    have hfun : (fun _ : ℝ ↦ (1 : ℝ)) - id = fun t : ℝ ↦ 1 - t := rfl
    rw [hfun] at hsub0
    convert hsub0 using 1
    ring
  have hcomp := (gaussBranchExt_hasDerivAt n h1x).comp x hsub
  have hfun2 : gaussBranchExt n ∘ (fun t : ℝ ↦ 1 - t) = renyiBranchExt n := rfl
  rw [hfun2] at hcomp
  convert hcomp using 1
  ring

private lemma renyiBranchExt_deriv (n : ℕ+) {x : ℝ} (hx : x ≠ 1) :
    deriv (renyiBranchExt n) x = 1 / (1 - x) ^ 2 :=
  (renyiBranchExt_hasDerivAt n hx).deriv

private lemma renyi_hext_c1 (n : ℕ+) :
    ContDiffOn ℝ 1 (renyiBranchExt n) (Iio (1 : ℝ)) := by
  have hinv : ContDiffOn ℝ 1 (fun t : ℝ ↦ (1 - t)⁻¹) (Iio (1 : ℝ)) :=
    (contDiffOn_const.sub contDiffOn_id).inv fun x hx ↦ sub_ne_zero.mpr (ne_of_gt hx)
  have hfun : renyiBranchExt n = fun t : ℝ ↦ (1 - t)⁻¹ - ((n : ℕ) : ℝ) := by
    ext t; simp [renyiBranchExt, one_div]
  rw [hfun]
  exact hinv.sub contDiffOn_const

private lemma renyi_hext_inj (n : ℕ+) : InjOn (renyiBranchExt n) (Iio (1 : ℝ)) := by
  intro x _ y _ hxy
  dsimp [renyiBranchExt] at hxy
  have h2 : 1 - x = 1 - y :=
    inv_injective (by simpa only [one_div] using (show 1 / (1 - x) = 1 / (1 - y) by linarith))
  linarith

private lemma renyi_hasDerivAt_of_mem_interval {n : ℕ+} {x : ℝ}
    (hx : x ∈ Ioo (renyiL n) (renyiR n)) :
    HasDerivAt renyiFun (1 / (1 - x) ^ 2) x := by
  have h1x : 1 - x ∈ Ioo (gaussL n) (gaussR n) := (mem_Ioo_renyi_iff n x).mp hx
  have hxlt1 : x < 1 := by
    have : (0 : ℝ) < 1 - x := lt_trans (by dsimp [gaussL]; positivity) h1x.1
    linarith
  have hev : renyiFun =ᶠ[𝓝 x] renyiBranchExt n :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) (renyi_hext_eq n)
  exact (renyiBranchExt_hasDerivAt n (ne_of_lt hxlt1)).congr_of_eventuallyEq hev

private lemma renyi_hexp :
    ∃ (p : ℝ) (m : ℕ), 1 ≤ m ∧
      p ∈ (⋃ n : ℕ+, Icc (renyiL n) (renyiR n)) ∧
      renyiFun p = p ∧
      (∃ n : ℕ+, p ∈ Icc (renyiL n) (renyiR n) ∧ renyiBranchExt n p = p ∧
        1 ≤ |deriv (renyiBranchExt n) p|) ∧
      ∀ x : ℝ, (∀ k < m, (renyiFun^[k]) x ∈ ⋃ n : ℕ+, Ioo (renyiL n) (renyiR n)) →
        x ≠ p → 1 < |deriv (renyiFun^[m]) x| := by
  have h0_mem : (0 : ℝ) ∈ Icc (renyiL 1) (renyiR 1) := by dsimp [renyiL, renyiR]; norm_num
  have h0_fix : renyiFun 0 = 0 := by rw [renyiFun_of_ne_one zero_ne_one]; norm_num
  refine ⟨0, 1, le_rfl, mem_iUnion.mpr ⟨1, h0_mem⟩, h0_fix, ?_, ?_⟩
  · refine ⟨1, h0_mem, by dsimp [renyiBranchExt]; norm_num, ?_⟩
    rw [renyiBranchExt_deriv 1 zero_ne_one]; norm_num
  · intro x hx _
    have hx0 : x ∈ ⋃ n : ℕ+, Ioo (renyiL n) (renyiR n) := by
      simpa only [Function.iterate_zero_apply] using hx 0 Nat.zero_lt_one
    obtain ⟨n, hxn⟩ := mem_iUnion.mp hx0
    have h1x := (mem_Ioo_renyi_iff n x).mp hxn
    have h1x_pos : (0 : ℝ) < 1 - x := lt_trans (by dsimp [gaussL]; positivity) h1x.1
    have h1x_lt1 : 1 - x < 1 := lt_of_lt_of_le h1x.2 (gauss_hbounds n).2.2
    have hderiv : deriv renyiFun x = 1 / (1 - x) ^ 2 :=
      (renyi_hasDerivAt_of_mem_interval hxn).deriv
    simp only [Function.iterate_one, hderiv,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (1 - x) ^ 2)]
    rw [one_lt_div (sq_pos_of_pos h1x_pos)]
    nlinarith

private lemma renyi_hfull (n : ℕ+) :
    closure (renyiFun '' Ioo (renyiL n) (renyiR n)) = Icc (0 : ℝ) 1 := by
  have himg : renyiFun '' Ioo (renyiL n) (renyiR n) = gaussFun '' Ioo (gaussL n) (gaussR n) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      rw [renyiFun_eq_gaussFun_one_sub]
      exact ⟨1 - x, (mem_Ioo_renyi_iff n x).mp hx, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      refine ⟨1 - y, (mem_Ioo_renyi_iff n (1 - y)).mpr (by simpa using hy), ?_⟩
      rw [renyiFun_eq_gaussFun_one_sub]; ring_nf
  rw [himg, gauss_hfull n]

private lemma renyi_hderiv (n : ℕ+) (x : ℝ) (hx : x ∈ Icc (renyiL n) (renyiR n)) :
    (4 : ℝ)⁻¹ * ((n : ℕ) : ℝ) ^ (2 : ℝ) ≤ |deriv (renyiBranchExt n) x| ∧
    |deriv (renyiBranchExt n) x| ≤ 4 * ((n : ℕ) : ℝ) ^ (2 : ℝ) := by
  have h1x : 1 - x ∈ Icc (gaussL n) (gaussR n) := (mem_Icc_renyi_iff n x).mp hx
  have h1x_pos : (0 : ℝ) < 1 - x := lt_of_lt_of_le (by dsimp [gaussL]; positivity) h1x.1
  have heq : |deriv (renyiBranchExt n) x| = |deriv (gaussBranchExt n) (1 - x)| := by
    rw [renyiBranchExt_deriv n (fun h ↦ by linarith), gaussBranchExt_deriv n h1x_pos.ne',
      abs_div, abs_div, abs_neg, abs_one]
  rw [heq]
  exact gauss_hderiv n (1 - x) h1x

/-- The Rényi map bundled as a `MarkovRenyiMap` with branches `I_n = ((n-1)/n, n/(n+1))`,
parabolic fixed point `0`, and growth exponent `γ = 2`. -/
noncomputable def renyiMap : MarkovRenyiMap where
  l := fun n ↦ (((n : ℕ) : ℝ) - 1) / ((n : ℕ) : ℝ)
  r := fun n ↦ ((n : ℕ) : ℝ) / (((n : ℕ) : ℝ) + 1)
  hbounds := by exact renyi_hbounds
  hdisj := by exact renyi_hdisj
  toFun := renyiFun
  hmaps := by exact renyi_hmaps
  hadj := by
    refine adj_of_left_succ_eq_right (fun n ↦ (renyi_hbounds n).2.1) fun n ↦ ?_
    have hn1 : (((n : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hn1]
    ring
  branchExt := fun n x ↦ 1 / (1 - x) - ((n : ℕ) : ℝ)
  branchNbhd := fun _ ↦ Iio (1 : ℝ)
  hnbhd_open := fun _ ↦ isOpen_Iio
  hnbhd_sub := by
    intro n x hx
    have h1x : 1 - x ∈ Icc (gaussL n) (gaussR n) := (mem_Icc_renyi_iff n x).mp hx
    have hpos : (0 : ℝ) < 1 - x := lt_of_lt_of_le (by dsimp [gaussL]; positivity) h1x.1
    change x < 1; linarith
  hext_eq := by exact renyi_hext_eq
  hext_c1 := by exact renyi_hext_c1
  hext_inj := by exact renyi_hext_inj
  hext_deriv_ne := by
    intro n x hx
    have hne : x ≠ 1 := ne_of_lt hx
    change deriv (renyiBranchExt n) x ≠ 0
    rw [renyiBranchExt_deriv n hne]
    exact div_ne_zero one_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm hne)))
  hexp := by exact renyi_hexp
  hfull := by exact renyi_hfull
  γ := 2
  hγ := by norm_num
  C := 4
  hC := by norm_num
  hderiv := by exact renyi_hderiv

/-- The growth exponent of the Rényi map is `γ = 2`. -/
@[simp]
theorem renyiMap_gamma : renyiMap.γ = 2 := rfl

/-- The Rényi map covers the entire open unit interval `(0, 1)`. -/
theorem renyiMap_isFullInterval : renyiMap.IsFullInterval := by
  intro x hx
  have h1x : 1 - x ∈ gaussMap.domain :=
    gaussMap_isFullInterval ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rw [gaussMap.domain_eq_iUnion_Icc, mem_iUnion] at h1x
  obtain ⟨n, hn⟩ := h1x
  rw [renyiMap.domain_eq_iUnion_Icc, mem_iUnion]
  exact ⟨n, (mem_Icc_renyi_iff n x).mpr hn⟩

/-- Zero is a parabolic fixed point of the Rényi map. -/
theorem renyiMap_parabolic_zero : renyiMap.IsParabolicFixedPt 0 := by
  have h0_mem : (0 : ℝ) ∈ Icc (renyiL 1) (renyiR 1) := by dsimp [renyiL, renyiR]; norm_num
  refine ⟨?_, ?_, 1, ?_, ?_, ?_⟩
  · rw [renyiMap.domain_eq_iUnion_Icc, mem_iUnion]
    exact ⟨1, h0_mem⟩
  · change renyiFun 0 = 0
    rw [renyiFun_of_ne_one zero_ne_one]; norm_num
  · rw [renyiMap.closure_interval_eq_Icc]
    exact h0_mem
  · change renyiBranchExt 1 0 = 0
    dsimp [renyiBranchExt]; norm_num
  · change |deriv (renyiBranchExt 1) 0| = 1
    rw [renyiBranchExt_deriv 1 zero_ne_one]; norm_num

private lemma renyiFun_iterate_near_zero {m : ℕ} {x : ℝ} (hx0 : 0 < x)
    (hxm : x < 1 / ((m : ℝ) + 1)) :
    ∀ k ≤ m, (renyiFun^[k]) x = x / (1 - (k : ℝ) * x) ∧
      (k < m → (renyiFun^[k]) x ∈ renyiMap.interval 1) := by
  have hm1x : ((m : ℝ) + 1) * x < 1 := by
    linarith [(lt_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)).mp hxm]
  intro k hk
  induction k with
  | zero =>
    refine ⟨by simp, fun hlt ↦ ?_⟩
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    have hlt2 : x < 1 / 2 :=
      lt_of_lt_of_le hxm (one_div_le_one_div_of_le (by norm_num) (by linarith))
    change x ∈ Ioo (renyiL 1) (renyiR 1)
    dsimp [renyiL, renyiR]; constructor <;> linarith
  | succ k ih =>
    obtain ⟨hval, hmem⟩ := ih (Nat.le_of_succ_le hk)
    have hmemk : (renyiFun^[k]) x ∈ Ioo (renyiL 1) (renyiR 1) := hmem (Nat.lt_of_succ_le hk)
    have hdenk : 0 < 1 - (k : ℝ) * x := by
      have : (k : ℝ) * x ≤ ((m : ℝ) + 1) * x :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (show k ≤ m + 1 by omega)) hx0.le
      linarith
    have hdenk1 : 0 < 1 - ((k : ℝ) + 1) * x := by
      have : ((k : ℝ) + 1) * x ≤ ((m : ℝ) + 1) * x :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (show k + 1 ≤ m + 1 by omega)) hx0.le
      linarith
    have hsub_eq : 1 - x / (1 - (k : ℝ) * x) = (1 - ((k : ℝ) + 1) * x) / (1 - (k : ℝ) * x) := by
      rw [eq_div_iff hdenk.ne', sub_mul, one_mul, div_mul_cancel₀ _ hdenk.ne']
      ring
    have hnext : (renyiFun^[k + 1]) x = x / (1 - ((k + 1 : ℕ) : ℝ) * x) := by
      rw [Function.iterate_succ_apply', renyi_hext_eq 1 hmemk, hval]
      dsimp [renyiBranchExt]
      rw [hsub_eq]
      push_cast
      field_simp [hdenk.ne', hdenk1.ne']
      ring
    refine ⟨hnext, fun hlt ↦ ?_⟩
    rw [hnext]
    change x / (1 - ((k + 1 : ℕ) : ℝ) * x) ∈ Ioo (renyiL 1) (renyiR 1)
    dsimp [renyiL, renyiR]
    have hden_pos : 0 < 1 - ((k + 1 : ℕ) : ℝ) * x := by push_cast; exact hdenk1
    refine ⟨by norm_num; exact div_pos hx0 hdenk1, ?_⟩
    have h2 : ((k + 3 : ℕ) : ℝ) * x < 1 := lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (show k + 3 ≤ m + 1 by omega)) hx0.le) hm1x
    simp only [Nat.cast_one]
    rw [div_lt_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 1 + 1)]
    push_cast at h2 ⊢
    linarith

/-- The Rényi map is not uniformly expanding: arbitrarily close to the parabolic fixed point `0`,
the `m`-step derivative approaches `1`. -/
theorem renyiMap_not_uniformlyExpanding : ¬ renyiMap.IsUniformlyExpanding := by
  rintro ⟨m, c, hm, hc, hexp⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hsqrt_gt : (1 : ℝ) < Real.sqrt c := (Real.lt_sqrt zero_le_one).mpr (by linarith)
  have hinv_lt : (Real.sqrt c)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsqrt_gt
  let x : ℝ := min (1 / (2 * ((m : ℝ) + 1))) ((1 - (Real.sqrt c)⁻¹) / (2 * (m : ℝ)))
  have hx_pos : 0 < x := lt_min (by positivity) (div_pos (by linarith) (by positivity))
  have hx_lt : x < 1 / ((m : ℝ) + 1) :=
    lt_of_le_of_lt (min_le_left _ _) (one_div_lt_one_div_of_lt (by positivity) (by linarith))
  have hmx_lt : (m : ℝ) * x < 1 - (Real.sqrt c)⁻¹ := by
    have hmul : (m : ℝ) * x ≤ (1 - (Real.sqrt c)⁻¹) / 2 := by
      calc (m : ℝ) * x ≤ (m : ℝ) * ((1 - (Real.sqrt c)⁻¹) / (2 * (m : ℝ))) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hm_pos.le
        _ = (1 - (Real.sqrt c)⁻¹) / 2 := by field_simp [hm_pos.ne']
    linarith
  have hopen : ∀ k < m, (renyiFun^[k]) x ∈ renyiMap.openUnion := fun k hk ↦
    (renyiMap.mem_openUnion_iff).mpr
      ⟨1, (renyiFun_iterate_near_zero hx_pos hx_lt k (Nat.le_of_lt hk)).2 hk⟩
  have hbound : c ≤ |deriv (renyiFun^[m]) x| := hexp x hopen
  have hev : renyiFun^[m] =ᶠ[𝓝 x] fun y : ℝ ↦ y / (1 - (m : ℝ) * y) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ⟨hx_pos, hx_lt⟩) fun y hy ↦
      (renyiFun_iterate_near_zero hy.1 hy.2 m le_rfl).1
  have hden_pos : 0 < 1 - (m : ℝ) * x := by
    have : (0 : ℝ) < (Real.sqrt c)⁻¹ := inv_pos.mpr (by linarith)
    linarith
  have hd_rat : HasDerivAt (fun y : ℝ ↦ y / (1 - (m : ℝ) * y)) (1 / (1 - (m : ℝ) * x) ^ 2) x := by
    have hden_d : HasDerivAt (fun y : ℝ ↦ 1 - (m : ℝ) * y) (-(m : ℝ)) x := by
      have h1 := (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).const_mul (m : ℝ))
      have hfun : (fun _ : ℝ ↦ (1 : ℝ)) - (fun y : ℝ ↦ (m : ℝ) * id y) =
          fun y : ℝ ↦ 1 - (m : ℝ) * y := rfl
      rw [hfun] at h1
      convert h1 using 1
      ring
    have hq := (hasDerivAt_id x).div hden_d hden_pos.ne'
    have hfun : id / (fun y : ℝ ↦ 1 - (m : ℝ) * y) = fun y : ℝ ↦ y / (1 - (m : ℝ) * y) := rfl
    rw [hfun] at hq
    simp only [id_eq] at hq
    convert hq using 1
    ring
  have hderiv_eq : deriv (renyiFun^[m]) x = 1 / (1 - (m : ℝ) * x) ^ 2 :=
    (hd_rat.congr_of_eventuallyEq hev).deriv
  rw [hderiv_eq, abs_of_pos (by positivity)] at hbound
  have hsq_gt : c⁻¹ < (1 - (m : ℝ) * x) ^ 2 := by
    have hinv_pos : (0 : ℝ) < (Real.sqrt c)⁻¹ := inv_pos.mpr (by linarith)
    have hsq : ((Real.sqrt c)⁻¹) ^ 2 = c⁻¹ := by rw [inv_pow, Real.sq_sqrt (by linarith)]
    nlinarith
  have hlt_c : 1 / (1 - (m : ℝ) * x) ^ 2 < c := by
    rw [div_lt_iff₀ (sq_pos_of_pos hden_pos)]
    have hc_pos : (0 : ℝ) < c := by linarith
    have := mul_lt_mul_of_pos_right hsq_gt hc_pos
    rw [inv_mul_cancel₀ hc_pos.ne'] at this
    linarith
  linarith

/-! ### Counterexample without `IsFullInterval` -/

private noncomputable def tenthL (n : ℕ+) : ℝ := 1 / (10 * (((n : ℕ) : ℝ) + 1))
private noncomputable def tenthR (n : ℕ+) : ℝ := 1 / (10 * ((n : ℕ) : ℝ))
private noncomputable def tenthLen (n : ℕ+) : ℝ := 1 / (10 * ((n : ℕ) : ℝ) * (((n : ℕ) : ℝ) + 1))
private noncomputable def tenthBranchExt (n : ℕ+) (x : ℝ) : ℝ :=
  10 * ((n : ℕ) : ℝ) * (((n : ℕ) : ℝ) + 1) * x - ((n : ℕ) : ℝ)

/-- Piecewise affine map `T : ℝ → ℝ` sending each branch `[1/(10(n+1)), 1/(10n)]` affinely onto
`[0, 1]`, equal to `1` at `1/10` and `0` outside `(0, 1/10]`. -/
noncomputable def tenthFun (x : ℝ) : ℝ := by
  classical
  exact if h : ∃ n : ℕ+, x ∈ Ico (1 / (10 * (((n : ℕ) : ℝ) + 1))) (1 / (10 * ((n : ℕ) : ℝ))) then
    10 * ((h.choose : ℕ) : ℝ) * (((h.choose : ℕ) : ℝ) + 1) * x - ((h.choose : ℕ) : ℝ)
  else if x = 1 / 10 then 1 else 0

private lemma tenth_hbounds (n : ℕ+) :
    0 ≤ tenthL n ∧ tenthL n < tenthR n ∧ tenthR n ≤ 1 := by
  have hn : (1 : ℝ) ≤ ((n : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt n.pos
  refine ⟨by dsimp [tenthL]; positivity, ?_, ?_⟩
  · exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  · exact div_le_one_of_le₀ (by linarith) (by positivity)

private lemma tenth_Ico_disjoint :
    Pairwise fun m n : ℕ+ ↦
      Disjoint (Ico (tenthL m) (tenthR m)) (Ico (tenthL n) (tenthR n)) :=
  pairwise_disjoint_reciprocal_Ico (c := 10) (by norm_num)

private lemma tenth_hdisj :
    Pairwise fun m n : ℕ+ ↦
      Disjoint (Ioo (tenthL m) (tenthR m)) (Ioo (tenthL n) (tenthR n)) :=
  fun _ _ hne ↦ (tenth_Ico_disjoint hne).mono Ioo_subset_Ico_self Ioo_subset_Ico_self

private lemma tenthFun_eq_branchExt_of_mem_Ico {n : ℕ+} {x : ℝ}
    (hx : x ∈ Ico (tenthL n) (tenthR n)) :
    tenthFun x = tenthBranchExt n x := by
  classical
  have hex : ∃ m : ℕ+, x ∈ Ico (tenthL m) (tenthR m) := ⟨n, hx⟩
  have hch : hex.choose = n := by
    by_contra hne
    exact Set.disjoint_left.mp (tenth_Ico_disjoint hne) hex.choose_spec hx
  change (if h : ∃ m : ℕ+, x ∈ Ico (tenthL m) (tenthR m) then
      tenthBranchExt h.choose x else if x = 1 / 10 then 1 else 0) = tenthBranchExt n x
  simp only [hex, ↓reduceDIte, hch]

private lemma tenthBranchExt_endpoints (n : ℕ+) :
    tenthBranchExt n (tenthL n) = 0 ∧ tenthBranchExt n (tenthR n) = 1 := by
  have hn : ((n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
  have hn1 : (((n : ℕ) : ℝ) + 1) ≠ 0 := by positivity
  constructor
  · dsimp [tenthBranchExt, tenthL]; field_simp [hn1]; ring
  · dsimp [tenthBranchExt, tenthR]; field_simp [hn]; ring

private lemma tenthBranchExt_mapsTo_Icc (n : ℕ+) {x : ℝ} (hx : x ∈ Icc (tenthL n) (tenthR n)) :
    tenthBranchExt n x ∈ Icc (0 : ℝ) 1 := by
  have hpos : (0 : ℝ) < 10 * ((n : ℕ) : ℝ) * (((n : ℕ) : ℝ) + 1) := by positivity
  obtain ⟨hlow, hhi⟩ := tenthBranchExt_endpoints n
  exact ⟨by rw [← hlow]; dsimp [tenthBranchExt]; nlinarith [hx.1],
    by rw [← hhi]; dsimp [tenthBranchExt]; nlinarith [hx.2]⟩

private lemma tenthFun_mem_Icc (x : ℝ) : tenthFun x ∈ Icc (0 : ℝ) 1 := by
  classical
  change (if h : ∃ m : ℕ+, x ∈ Ico (tenthL m) (tenthR m) then
      tenthBranchExt h.choose x else if x = 1 / 10 then 1 else 0) ∈ Icc (0 : ℝ) 1
  split_ifs with h1 h2
  · exact tenthBranchExt_mapsTo_Icc h1.choose (Ico_subset_Icc_self h1.choose_spec)
  · exact right_mem_Icc.mpr zero_le_one
  · exact left_mem_Icc.mpr zero_le_one

private lemma tenthBranchExt_hasDerivAt (n : ℕ+) (x : ℝ) :
    HasDerivAt (tenthBranchExt n) (10 * ((n : ℕ) : ℝ) * (((n : ℕ) : ℝ) + 1)) x := by
  have h := ((hasDerivAt_id x).const_mul (10 * ((n : ℕ) : ℝ) * (((n : ℕ) : ℝ) + 1))).sub
    (hasDerivAt_const x ((n : ℕ) : ℝ))
  have hfun : (fun y : ℝ ↦ 10 * ((n : ℕ) : ℝ) * (((n : ℕ) : ℝ) + 1) * id y) -
      (fun _ ↦ ((n : ℕ) : ℝ)) = tenthBranchExt n := rfl
  rw [hfun] at h
  convert h using 1
  ring

private lemma tenthBranchExt_deriv (n : ℕ+) (x : ℝ) :
    deriv (tenthBranchExt n) x = 10 * ((n : ℕ) : ℝ) * (((n : ℕ) : ℝ) + 1) :=
  (tenthBranchExt_hasDerivAt n x).deriv

private lemma tenth_hext_c1 (n : ℕ+) : ContDiffOn ℝ 1 (tenthBranchExt n) univ :=
  (contDiffOn_const.mul contDiffOn_id).sub contDiffOn_const

private lemma tenth_hext_inj (n : ℕ+) : InjOn (tenthBranchExt n) univ := by
  intro x _ y _ hxy
  dsimp [tenthBranchExt] at hxy
  have hpos : (0 : ℝ) < 10 * ((n : ℕ) : ℝ) * (((n : ℕ) : ℝ) + 1) := by positivity
  nlinarith

private lemma tenth_hexp :
    ∃ (p : ℝ) (m : ℕ), 1 ≤ m ∧
      p ∈ (⋃ n : ℕ+, Icc (tenthL n) (tenthR n)) ∧
      tenthFun p = p ∧
      (∃ n : ℕ+, p ∈ Icc (tenthL n) (tenthR n) ∧ tenthBranchExt n p = p ∧
        1 ≤ |deriv (tenthBranchExt n) p|) ∧
      ∀ x : ℝ, (∀ k < m, (tenthFun^[k]) x ∈ ⋃ n : ℕ+, Ioo (tenthL n) (tenthR n)) →
        x ≠ p → 1 < |deriv (tenthFun^[m]) x| := by
  have hp_mem : (1 / 19 : ℝ) ∈ Ioo (tenthL 1) (tenthR 1) := by dsimp [tenthL, tenthR]; norm_num
  have hp_ext_fix : tenthBranchExt 1 (1 / 19) = 1 / 19 := by dsimp [tenthBranchExt]; norm_num
  have hp_fix : tenthFun (1 / 19) = 1 / 19 :=
    (tenthFun_eq_branchExt_of_mem_Ico (Ioo_subset_Ico_self hp_mem)).trans hp_ext_fix
  refine ⟨1 / 19, 1, le_rfl, mem_iUnion.mpr ⟨1, Ioo_subset_Icc_self hp_mem⟩, hp_fix, ?_, ?_⟩
  · refine ⟨1, Ioo_subset_Icc_self hp_mem, hp_ext_fix, ?_⟩
    rw [tenthBranchExt_deriv 1]; norm_num
  · intro x hx _
    have hx0 : x ∈ ⋃ n : ℕ+, Ioo (tenthL n) (tenthR n) := by
      simpa only [Function.iterate_zero_apply] using hx 0 Nat.zero_lt_one
    obtain ⟨n, hxn⟩ := mem_iUnion.mp hx0
    have hev : tenthFun =ᶠ[𝓝 x] tenthBranchExt n :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hxn) fun y hy ↦
        tenthFun_eq_branchExt_of_mem_Ico (Ioo_subset_Ico_self hy)
    have hderiv : deriv tenthFun x = 10 * ((n : ℕ) : ℝ) * (((n : ℕ) : ℝ) + 1) :=
      ((tenthBranchExt_hasDerivAt n x).congr_of_eventuallyEq hev).deriv
    have hn : (1 : ℝ) ≤ ((n : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt n.pos
    have hpos : (0 : ℝ) < 10 * ((n : ℕ) : ℝ) * (((n : ℕ) : ℝ) + 1) := by positivity
    simp only [Function.iterate_one, hderiv, abs_of_pos hpos]
    nlinarith

private lemma tenth_hfull (n : ℕ+) :
    closure (tenthFun '' Ioo (tenthL n) (tenthR n)) = Icc (0 : ℝ) 1 := by
  have heq : EqOn tenthFun (tenthBranchExt n) (Ioo (tenthL n) (tenthR n)) :=
    fun _ hx ↦ tenthFun_eq_branchExt_of_mem_Ico (Ioo_subset_Ico_self hx)
  have himg : tenthFun '' Ioo (tenthL n) (tenthR n) = Ioo (0 : ℝ) 1 := by
    rw [Set.EqOn.image_eq heq]
    have hpos : (0 : ℝ) < 10 * ((n : ℕ) : ℝ) * (((n : ℕ) : ℝ) + 1) := by positivity
    obtain ⟨hlow, hhi⟩ := tenthBranchExt_endpoints n
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨by rw [← hlow]; dsimp [tenthBranchExt]; nlinarith [hx.1],
        by rw [← hhi]; dsimp [tenthBranchExt]; nlinarith [hx.2]⟩
    · intro y hy
      let x := (y + ((n : ℕ) : ℝ)) / (10 * ((n : ℕ) : ℝ) * (((n : ℕ) : ℝ) + 1))
      refine ⟨x, ⟨?_, ?_⟩, ?_⟩
      · dsimp [x, tenthL]; rw [div_lt_div_iff₀ (by positivity) hpos]; nlinarith [hy.1]
      · dsimp [x, tenthR]; rw [div_lt_div_iff₀ hpos (by positivity)]; nlinarith [hy.2]
      · dsimp [x, tenthBranchExt]; field_simp [hpos.ne']; ring
  rw [himg, closure_Ioo zero_ne_one]

private lemma tenth_hderiv (n : ℕ+) (x : ℝ) :
    (20 : ℝ)⁻¹ * ((n : ℕ) : ℝ) ^ (2 : ℝ) ≤ |deriv (tenthBranchExt n) x| ∧
    |deriv (tenthBranchExt n) x| ≤ 20 * ((n : ℕ) : ℝ) ^ (2 : ℝ) := by
  have hn : (1 : ℝ) ≤ ((n : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt n.pos
  rw [tenthBranchExt_deriv n x, abs_of_pos (by positivity), Real.rpow_two]
  constructor <;> nlinarith

/-- A piecewise affine Markov-Rényi map supported on `(0, 1/10]` with total branch length `1/10`
and growth exponent `γ = 2`, serving as a counterexample when `IsFullInterval` is omitted. -/
noncomputable def tenthMap : MarkovRenyiMap where
  l := fun n ↦ 1 / (10 * (((n : ℕ) : ℝ) + 1))
  r := fun n ↦ 1 / (10 * ((n : ℕ) : ℝ))
  hbounds := by exact tenth_hbounds
  hdisj := by exact tenth_hdisj
  toFun := tenthFun
  hmaps := by intro x _; exact tenthFun_mem_Icc x
  hadj := by
    exact adj_of_right_succ_eq_left (fun n ↦ (tenth_hbounds n).2.1) (fun n ↦ by simp)
  branchExt := fun n x ↦ 10 * ((n : ℕ) : ℝ) * (((n : ℕ) : ℝ) + 1) * x - ((n : ℕ) : ℝ)
  branchNbhd := fun _ ↦ univ
  hnbhd_open := fun _ ↦ isOpen_univ
  hnbhd_sub := fun _ ↦ subset_univ _
  hext_eq := by intro n _ hx; exact tenthFun_eq_branchExt_of_mem_Ico (Ioo_subset_Ico_self hx)
  hext_c1 := by exact tenth_hext_c1
  hext_inj := by exact tenth_hext_inj
  hext_deriv_ne := by
    intro n x _
    change deriv (tenthBranchExt n) x ≠ 0
    rw [tenthBranchExt_deriv n x]
    positivity
  hexp := by exact tenth_hexp
  hfull := by exact tenth_hfull
  γ := 2
  hγ := by norm_num
  C := 20
  hC := by norm_num
  hderiv := by intro n x _; exact tenth_hderiv n x

private lemma tenthMap_domain_eq_Ioc : tenthMap.domain = Ioc (0 : ℝ) (1 / 10) := by
  rw [tenthMap.domain_eq_iUnion_Icc]
  refine Subset.antisymm ?_ ?_
  · refine iUnion_subset fun n x hx ↦ ?_
    have hn : (1 : ℝ) ≤ ((n : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt n.pos
    have hpos : (0 : ℝ) < tenthL n := by dsimp [tenthL]; positivity
    have hle : tenthR n ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    exact ⟨lt_of_lt_of_le hpos hx.1, hx.2.trans hle⟩
  · intro x hx
    rw [mem_iUnion]
    exact mem_reciprocal_Icc (c := 10) (by norm_num) hx.1 hx.2

/-- `tenthMap` fails the full-interval coverage condition `IsFullInterval`. -/
theorem tenthMap_not_isFullInterval : ¬ tenthMap.IsFullInterval := by
  intro hfull
  have hmem : (1 / 2 : ℝ) ∈ tenthMap.domain := hfull ⟨by norm_num, by norm_num⟩
  rw [tenthMap_domain_eq_Ioc] at hmem
  norm_num at hmem

/-- The total branch length of `tenthMap` is `1 / 10`. -/
theorem tenthMap_tsum_len :
    (∑' n : ℕ+, ENNReal.ofReal (tenthMap.r n - tenthMap.l n)) = ENNReal.ofReal (1 / 10) := by
  rw [← tenthMap.volume_domain_eq_tsum, tenthMap_domain_eq_Ioc, Real.volume_Ioc, sub_zero]

private lemma tenth_dist_cylinder :
    ∀ (k : ℕ) (w : Fin k → ℕ+) {x y : ℝ},
      x ∈ tenthMap.cylinder w → y ∈ tenthMap.cylinder w →
      |x - y| = (∏ j : Fin k, tenthLen (w j)) * |(tenthFun^[k]) x - (tenthFun^[k]) y| := by
  intro k
  induction k with
  | zero => intro w x y _ _; simp
  | succ k ih =>
    intro w x y hx hy
    have hx0 : x ∈ Ioo (tenthL (w 0)) (tenthR (w 0)) := by
      have h0 := (tenthMap.mem_cylinder_iff).mp hx 0
      rw [Fin.val_zero, Function.iterate_zero_apply] at h0
      exact h0
    have hy0 : y ∈ Ioo (tenthL (w 0)) (tenthR (w 0)) := by
      have h0 := (tenthMap.mem_cylinder_iff).mp hy 0
      rw [Fin.val_zero, Function.iterate_zero_apply] at h0
      exact h0
    let w' : Fin k → ℕ+ := fun j ↦ w j.succ
    have hxw' : tenthFun x ∈ tenthMap.cylinder w' := by
      rw [tenthMap.mem_cylinder_iff]
      intro j
      have hj := (tenthMap.mem_cylinder_iff).mp hx j.succ
      rw [Fin.val_succ, Function.iterate_succ_apply] at hj
      exact hj
    have hyw' : tenthFun y ∈ tenthMap.cylinder w' := by
      rw [tenthMap.mem_cylinder_iff]
      intro j
      have hj := (tenthMap.mem_cylinder_iff).mp hy j.succ
      rw [Fin.val_succ, Function.iterate_succ_apply] at hj
      exact hj
    have hstep : |x - y| = tenthLen (w 0) * |tenthFun x - tenthFun y| := by
      rw [tenthFun_eq_branchExt_of_mem_Ico (Ioo_subset_Ico_self hx0),
        tenthFun_eq_branchExt_of_mem_Ico (Ioo_subset_Ico_self hy0)]
      dsimp [tenthBranchExt, tenthLen]
      have hpos : (0 : ℝ) < 10 * ((w 0 : ℕ) : ℝ) * (((w 0 : ℕ) : ℝ) + 1) := by positivity
      have hdiff :
          (10 * ((w 0 : ℕ) : ℝ) * (((w 0 : ℕ) : ℝ) + 1) * x - ((w 0 : ℕ) : ℝ)) -
          (10 * ((w 0 : ℕ) : ℝ) * (((w 0 : ℕ) : ℝ) + 1) * y - ((w 0 : ℕ) : ℝ)) =
          10 * ((w 0 : ℕ) : ℝ) * (((w 0 : ℕ) : ℝ) + 1) * (x - y) := by ring
      rw [hdiff, abs_mul, abs_of_pos hpos]
      field_simp [hpos.ne']
    rw [hstep, ih w' hxw' hyw', Fin.prod_univ_succ]
    simp only [w', Function.iterate_succ_apply]
    ring

private lemma tenth_ediam_cylinder_le {k : ℕ} (hk : 1 ≤ k) (w : Fin k → ℕ+) :
    Metric.ediam (tenthMap.cylinder w) ≤ ENNReal.ofReal (∏ j : Fin k, tenthLen (w j)) := by
  refine Metric.ediam_le fun x hx y hy ↦ ?_
  rw [edist_dist, Real.dist_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [tenth_dist_cylinder k w hx hy]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hxm : (tenthFun^[m + 1]) x ∈ Icc (0 : ℝ) 1 := by
    rw [Function.iterate_succ_apply']; exact tenthFun_mem_Icc _
  have hym : (tenthFun^[m + 1]) y ∈ Icc (0 : ℝ) 1 := by
    rw [Function.iterate_succ_apply']; exact tenthFun_mem_Icc _
  have hdiff_le : |(tenthFun^[m + 1]) x - (tenthFun^[m + 1]) y| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hxm.1, hym.2], by linarith [hxm.2, hym.1]⟩
  have hprod_nn : 0 ≤ ∏ j : Fin (m + 1), tenthLen (w j) :=
    Finset.prod_nonneg fun j _ ↦ by dsimp [tenthLen]; positivity
  nlinarith

private lemma tenth_cylinder_diam_uniform {k : ℕ} (hk : 1 ≤ k) (w : Fin k → ℕ+) :
    Metric.ediam (tenthMap.cylinder w) ≤ (ENNReal.ofReal (1 / 20)) ^ k := by
  refine (tenth_ediam_cylinder_le hk w).trans ?_
  rw [ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ by dsimp [tenthLen]; positivity)]
  calc ∏ j : Fin k, ENNReal.ofReal (tenthLen (w j))
      ≤ ∏ _j : Fin k, ENNReal.ofReal (1 / 20) := by
        refine Finset.prod_le_prod fun j _ ↦ ENNReal.ofReal_le_ofReal ?_
        have hn : (1 : ℝ) ≤ ((w j : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (w j).pos
        dsimp [tenthLen]
        exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    _ = (ENNReal.ofReal (1 / 20)) ^ k := by simp

private lemma tenthLen_rpow_le_telescope (n : ℕ+) :
    (tenthLen n) ^ (3 / 4 : ℝ) ≤
      (3 / 5 : ℝ) * (1 / Real.sqrt ((n : ℕ) : ℝ) - 1 / Real.sqrt (((n : ℕ) : ℝ) + 1)) := by
  set x : ℝ := ((n : ℕ) : ℝ)
  have hx1 : (1 : ℝ) ≤ x := by
    dsimp [x]
    exact Nat.one_le_cast.mpr n.pos
  have hxpos : 0 < x := by linarith
  have hx1pos : 0 < x + 1 := by linarith
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
  have hsx1 : 0 < Real.sqrt (x + 1) := Real.sqrt_pos.mpr hx1pos
  have hsum_pos : 0 < Real.sqrt (x + 1) + Real.sqrt x := by linarith
  have htel : 1 / Real.sqrt x - 1 / Real.sqrt (x + 1) =
      1 / (Real.sqrt x * Real.sqrt (x + 1) * (Real.sqrt (x + 1) + Real.sqrt x)) := by
    have hdiff : (Real.sqrt (x + 1) - Real.sqrt x) * (Real.sqrt (x + 1) + Real.sqrt x) = 1 := by
      nlinarith [Real.sq_sqrt hxpos.le, Real.sq_sqrt hx1pos.le]
    field_simp [hsx.ne', hsx1.ne', hsum_pos.ne']
    linarith
  have hlen_pos : 0 < tenthLen n := by dsimp [tenthLen]; positivity
  have hrhs_nn : 0 ≤ (3 / 5 : ℝ) * (1 / Real.sqrt x - 1 / Real.sqrt (x + 1)) := by
    rw [htel]; positivity
  have hpow4 : ((tenthLen n) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) ≤
      ((3 / 5 : ℝ) * (1 / Real.sqrt x - 1 / Real.sqrt (x + 1))) ^ (4 : ℕ) := by
    have hlhs4 : ((tenthLen n) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) = (tenthLen n) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlen_pos.le]; norm_num
    rw [hlhs4, htel]
    have hsq_sum : (Real.sqrt (x + 1) + Real.sqrt x) ^ 2 ≤ 4 * x + 2 := by
      nlinarith [Real.sq_sqrt hxpos.le, Real.sq_sqrt hx1pos.le,
        sq_nonneg (Real.sqrt (x + 1) - Real.sqrt x)]
    have h4_sum : (Real.sqrt (x + 1) + Real.sqrt x) ^ 4 ≤ 20 * x * (x + 1) := by
      have h1 : (Real.sqrt (x + 1) + Real.sqrt x) ^ 4 =
          ((Real.sqrt (x + 1) + Real.sqrt x) ^ 2) ^ 2 := by ring
      rw [h1]; nlinarith
    have hden4 : (Real.sqrt x * Real.sqrt (x + 1) * (Real.sqrt (x + 1) + Real.sqrt x)) ^ 4 =
        x ^ 2 * (x + 1) ^ 2 * (Real.sqrt (x + 1) + Real.sqrt x) ^ 4 := by
      have h1 : (Real.sqrt x) ^ 4 = x ^ 2 := by
        calc (Real.sqrt x) ^ 4 = ((Real.sqrt x) ^ 2) ^ 2 := by ring
          _ = x ^ 2 := by rw [Real.sq_sqrt hxpos.le]
      have h2 : (Real.sqrt (x + 1)) ^ 4 = (x + 1) ^ 2 := by
        calc (Real.sqrt (x + 1)) ^ 4 = ((Real.sqrt (x + 1)) ^ 2) ^ 2 := by ring
          _ = (x + 1) ^ 2 := by rw [Real.sq_sqrt hx1pos.le]
      calc (Real.sqrt x * Real.sqrt (x + 1) * (Real.sqrt (x + 1) + Real.sqrt x)) ^ 4
          = (Real.sqrt x) ^ 4 * (Real.sqrt (x + 1)) ^ 4 *
              (Real.sqrt (x + 1) + Real.sqrt x) ^ 4 := by ring
        _ = x ^ 2 * (x + 1) ^ 2 * (Real.sqrt (x + 1) + Real.sqrt x) ^ 4 := by rw [h1, h2]
    dsimp [tenthLen]
    change (1 / (10 * x * (x + 1))) ^ 3 ≤
      ((3 / 5 : ℝ) * (1 / (Real.sqrt x * Real.sqrt (x + 1) *
        (Real.sqrt (x + 1) + Real.sqrt x)))) ^ 4
    have hsimp1 : (1 / (10 * x * (x + 1))) ^ 3 = 1 / (1000 * x ^ 3 * (x + 1) ^ 3) := by
      rw [one_div_pow]; congr 1; ring
    have hsimp2 : ((3 / 5 : ℝ) * (1 / (Real.sqrt x * Real.sqrt (x + 1) *
        (Real.sqrt (x + 1) + Real.sqrt x)))) ^ 4 =
        81 / (625 * (x ^ 2 * (x + 1) ^ 2 * (Real.sqrt (x + 1) + Real.sqrt x) ^ 4)) := by
      rw [mul_pow, one_div_pow, hden4]
      field_simp; ring
    rw [hsimp1, hsimp2, div_le_div_iff₀ (by positivity) (by positivity)]
    have hprod_pos : 0 ≤ x ^ 3 * (x + 1) ^ 3 := by positivity
    calc 1 * (625 * (x ^ 2 * (x + 1) ^ 2 * (Real.sqrt (x + 1) + Real.sqrt x) ^ 4))
        ≤ 625 * (x ^ 2 * (x + 1) ^ 2 * (20 * x * (x + 1))) := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4_sum (by positivity))
            (by norm_num)
      _ = 12500 * (x ^ 3 * (x + 1) ^ 3) := by ring
      _ ≤ 81000 * (x ^ 3 * (x + 1) ^ 3) := by linarith
      _ = 81 * (1000 * x ^ 3 * (x + 1) ^ 3) := by ring
  exact le_of_pow_le_pow_left₀ (by norm_num) hrhs_nn hpow4

private lemma tenth_tsum_rpow_le :
    (∑' n : ℕ+, (ENNReal.ofReal (tenthLen n)) ^ (3 / 4 : ℝ)) ≤ ENNReal.ofReal (3 / 5) := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  let N : ℕ := s.sup (fun n : ℕ+ ↦ (n : ℕ))
  let f : ℕ → ℝ := fun k ↦ (3 / 5 : ℝ) * (1 / Real.sqrt ((k : ℝ) + 1) - 1 / Real.sqrt ((k : ℝ) + 2))
  have hf_nn : ∀ k : ℕ, 0 ≤ f k := fun k ↦
    mul_nonneg (by norm_num) (sub_nonneg.mpr
      (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (by linarith))))
  have hsum_le : ∑ n ∈ s, (ENNReal.ofReal (tenthLen n)) ^ (3 / 4 : ℝ) ≤
      ∑ n ∈ s, ENNReal.ofReal (f ((n : ℕ) - 1)) := by
    refine Finset.sum_le_sum fun n _ ↦ ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by dsimp [tenthLen]; positivity) (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcast1 : (((n : ℕ) - 1 : ℕ) : ℝ) + 1 = ((n : ℕ) : ℝ) := by
      rw [Nat.cast_sub (Nat.succ_le_of_lt n.pos)]; ring
    have hcast2 : (((n : ℕ) - 1 : ℕ) : ℝ) + 2 = ((n : ℕ) : ℝ) + 1 := by linarith
    simpa only [f, hcast1, hcast2] using tenthLen_rpow_le_telescope n
  refine hsum_le.trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hf_nn _]
  refine ENNReal.ofReal_le_ofReal ?_
  have hinj : Set.InjOn (fun n : ℕ+ ↦ (n : ℕ) - 1) (s : Set ℕ+) := by
    intro a _ b _ hab
    dsimp only at hab
    have ha := a.pos; have hb := b.pos
    exact PNat.eq (by omega)
  have hsub : s.image (fun n : ℕ+ ↦ (n : ℕ) - 1) ⊆ Finset.range N := by
    intro k hk
    obtain ⟨n, hns, rfl⟩ := Finset.mem_image.mp hk
    rw [Finset.mem_range]
    have hle : (n : ℕ) ≤ N := Finset.le_sup (f := fun m : ℕ+ ↦ (m : ℕ)) hns
    have hpos := n.pos
    omega
  calc ∑ n ∈ s, f ((n : ℕ) - 1)
      = ∑ k ∈ s.image (fun n : ℕ+ ↦ (n : ℕ) - 1), f k := (Finset.sum_image hinj).symm
    _ ≤ ∑ k ∈ Finset.range N, f k := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ hf_nn k
    _ = (3 / 5 : ℝ) * ∑ k ∈ Finset.range N,
          (1 / Real.sqrt ((k : ℝ) + 1) - 1 / Real.sqrt (((k + 1 : ℕ) : ℝ) + 1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have harg : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by push_cast; ring
        simp only [f, harg]
    _ = (3 / 5 : ℝ) * (1 / Real.sqrt ((0 : ℕ) + 1 : ℝ) - 1 / Real.sqrt ((N : ℝ) + 1)) := by
        rw [Finset.sum_range_sub' (fun k : ℕ ↦ 1 / Real.sqrt ((k : ℝ) + 1)) N]
    _ ≤ 3 / 5 := by
        have hsqrt0 : Real.sqrt (((0 : ℕ) : ℝ) + 1) = 1 := by norm_num
        rw [hsqrt0]
        have hnn : 0 ≤ 1 / Real.sqrt ((N : ℝ) + 1) := by positivity
        linarith

private lemma tsum_prod_fin_ennreal (f : ℕ+ → ℝ≥0∞) :
    ∀ k : ℕ, (∑' w : Fin k → ℕ+, ∏ j : Fin k, f (w j)) = (∑' n : ℕ+, f n) ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    let e : ℕ+ × (Fin k → ℕ+) ≃ (Fin (k + 1) → ℕ+) := Fin.consEquiv (fun _ ↦ ℕ+)
    rw [← e.tsum_eq]
    have hterm : ∀ p : ℕ+ × (Fin k → ℕ+),
        (∏ j : Fin (k + 1), f (e p j)) = f p.1 * ∏ j : Fin k, f (p.2 j) := fun p ↦ by
      rw [Fin.prod_univ_succ]; simp [e]
    simp_rw [hterm]
    rw [tsum_prod']
    simp_rw [ENNReal.tsum_mul_left, ih]
    rw [ENNReal.tsum_mul_right, pow_succ']

/-- The invariant repeller of `tenthMap` has Hausdorff dimension at most `3 / 4`. -/
theorem tenthMap_dimH_repeller_le :
    dimH tenthMap.repeller ≤ ENNReal.ofReal (3 / 4) := by
  let d : ℝ≥0 := ⟨3 / 4, by norm_num⟩
  have hμ : μH[(d : ℝ)] tenthMap.repeller = 0 := by
    rw [← nonpos_iff_eq_zero]
    have hr : Tendsto (fun k : ℕ ↦ (ENNReal.ofReal (1 / 20)) ^ k) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num))
    have ht : ∀ᶠ k : ℕ in atTop, ∀ w : Fin k → ℕ+,
        Metric.ediam (tenthMap.cylinder w) ≤ (ENNReal.ofReal (1 / 20)) ^ k := by
      filter_upwards [eventually_ge_atTop 1] with k hk w
      exact tenth_cylinder_diam_uniform hk w
    have hcov : ∀ᶠ k : ℕ in atTop,
        tenthMap.repeller ⊆ ⋃ w : Fin k → ℕ+, tenthMap.cylinder w := by
      refine Eventually.of_forall fun k x hx ↦
        mem_iUnion.mpr ⟨fun j : Fin k ↦ tenthMap.coding x j.1, ?_⟩
      rw [tenthMap.mem_cylinder_iff]
      intro j
      exact tenthMap.mem_interval_coding hx j.1
    have hle := Measure.hausdorffMeasure_le_liminf_tsum (d : ℝ) tenthMap.repeller
      (fun k : ℕ ↦ (ENNReal.ofReal (1 / 20)) ^ k) hr
      (fun k w ↦ tenthMap.cylinder w) ht hcov
    have hbound : ∀ᶠ k : ℕ in atTop,
        (∑' w : Fin k → ℕ+, Metric.ediam (tenthMap.cylinder w) ^ (d : ℝ)) ≤
          (ENNReal.ofReal (3 / 5)) ^ k := by
      filter_upwards [eventually_ge_atTop 1] with k hk
      calc ∑' w : Fin k → ℕ+, Metric.ediam (tenthMap.cylinder w) ^ (d : ℝ)
          ≤ ∑' w : Fin k → ℕ+, (ENNReal.ofReal (∏ j : Fin k, tenthLen (w j))) ^ (3 / 4 : ℝ) :=
            tsum_le_tsum fun w ↦
              ENNReal.rpow_le_rpow (tenth_ediam_cylinder_le hk w) (by norm_num)
        _ = ∑' w : Fin k → ℕ+, ∏ j : Fin k, (ENNReal.ofReal (tenthLen (w j))) ^ (3 / 4 : ℝ) := by
            refine tsum_congr fun w ↦ ?_
            rw [ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ by dsimp [tenthLen]; positivity)]
            have hprod : ∀ s : Finset (Fin k),
                (∏ j ∈ s, ENNReal.ofReal (tenthLen (w j))) ^ (3 / 4 : ℝ) =
                  ∏ j ∈ s, (ENNReal.ofReal (tenthLen (w j))) ^ (3 / 4 : ℝ) := by
              intro s
              classical
              induction s using Finset.induction_on with
              | empty => simp
              | insert a s ha ih =>
                rw [Finset.prod_insert ha, Finset.prod_insert ha,
                  ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ih]
            exact hprod Finset.univ
        _ = (∑' n : ℕ+, (ENNReal.ofReal (tenthLen n)) ^ (3 / 4 : ℝ)) ^ k :=
            tsum_prod_fin_ennreal (fun n : ℕ+ ↦ (ENNReal.ofReal (tenthLen n)) ^ (3 / 4 : ℝ)) k
        _ ≤ (ENNReal.ofReal (3 / 5)) ^ k := pow_le_pow_left' tenth_tsum_rpow_le k
    have hlim0 : Tendsto (fun k : ℕ ↦ (ENNReal.ofReal (3 / 5)) ^ k) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num))
    calc μH[(d : ℝ)] tenthMap.repeller
        ≤ liminf (fun k : ℕ ↦ ∑' w : Fin k → ℕ+, Metric.ediam (tenthMap.cylinder w) ^ (d : ℝ))
            atTop := hle
      _ ≤ liminf (fun k : ℕ ↦ (ENNReal.ofReal (3 / 5)) ^ k) atTop :=
          liminf_le_liminf hbound (by isBoundedDefault) (by isBoundedDefault)
      _ = 0 := hlim0.liminf_eq
  have hdim : dimH tenthMap.repeller ≤ (d : ℝ≥0∞) :=
    dimH_le_of_hausdorffMeasure_ne_top (by rw [hμ]; exact ENNReal.zero_ne_top)
  have hd_eq : (d : ℝ≥0∞) = ENNReal.ofReal (3 / 4) :=
    (ENNReal.ofReal_eq_coe_nnreal (by norm_num)).symm
  exact hdim.trans_eq hd_eq

/-- The invariant repeller of `tenthMap` has Hausdorff dimension strictly less than `1`. -/
theorem tenthMap_dimH_repeller_lt_one : dimH tenthMap.repeller < 1 := by
  refine lt_of_le_of_lt tenthMap_dimH_repeller_le ?_
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)

/-- The invariant repeller of `tenthMap` has Lebesgue measure zero. -/
theorem tenthMap_volume_repeller_eq_zero : volume tenthMap.repeller = 0 := by
  rw [← hausdorffMeasure_real]
  exact hausdorffMeasure_of_dimH_lt (d := 1) (by simpa using tenthMap_dimH_repeller_lt_one)

/-- Without `IsFullInterval`, the `α = 0` Lebesgue measure and full Hausdorff dimension assertions
fail for `tenthMap` for every scaling function `ψ : ℕ → ℝ`. -/
theorem tenthMap_refutes_case0 (ψ : ℕ → ℝ) :
    volume (tenthMap.fastLyapunovLevelSet ψ 0) = 0 ∧
    volume (tenthMap.fastLyapunovLevelSet ψ 0) ≠
      ∑' n : ℕ+, ENNReal.ofReal (tenthMap.r n - tenthMap.l n) ∧
    tenthMap.fastLyapunovSpectrum ψ 0 < 1 ∧
    tenthMap.upperFastLyapunovSpectrum ψ 0 < 1 ∧
    tenthMap.lowerFastLyapunovSpectrum ψ 0 < 1 := by
  have hsub1 : tenthMap.fastLyapunovLevelSet ψ 0 ⊆ tenthMap.repeller := fun _ hx ↦ hx.1
  have hsub2 : tenthMap.upperFastLyapunovLevelSet ψ 0 ⊆ tenthMap.repeller := fun _ hx ↦ hx.1
  have hsub3 : tenthMap.lowerFastLyapunovLevelSet ψ 0 ⊆ tenthMap.repeller := fun _ hx ↦ hx.1
  have hvol : volume (tenthMap.fastLyapunovLevelSet ψ 0) = 0 :=
    measure_mono_null hsub1 tenthMap_volume_repeller_eq_zero
  have hne : volume (tenthMap.fastLyapunovLevelSet ψ 0) ≠
      ∑' n : ℕ+, ENNReal.ofReal (tenthMap.r n - tenthMap.l n) := by
    rw [hvol, tenthMap_tsum_len]
    exact ne_of_lt (ENNReal.ofReal_pos.mpr (by norm_num))
  refine ⟨hvol, hne, ?_, ?_, ?_⟩
  · exact (dimH_mono hsub1).trans_lt tenthMap_dimH_repeller_lt_one
  · exact (dimH_mono hsub2).trans_lt tenthMap_dimH_repeller_lt_one
  · exact (dimH_mono hsub3).trans_lt tenthMap_dimH_repeller_lt_one

end Papers.arxiv_2506_16291
