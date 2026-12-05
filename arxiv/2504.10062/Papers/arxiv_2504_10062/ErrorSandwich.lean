module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Jawecki, "Computing the unitary best
   approximant to the exponential function", arXiv:2504.10062, https://arxiv.org/abs/2504.10062.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_10062.Basic

/-!
# Section 2: de la Vallée–Poussin Lower Bounds, Symmetry, and Error Sandwich

This module formalizes Subsections 2.1 (`prop:ValleePoussin`) and 2.2 (`prop:symmetry` and
`cor:errsandwich`) of Tobias Jawecki, *"Computing the unitary best approximant to the exponential
function"* (`arXiv:2504.10062`).

## Main declarations

* `Papers.arxiv_2504_10062.prop_ValleePoussin`: de la Vallée–Poussin phase-error and
  approximation-error lower bounds (`(2.7)` and `(2.8)`).
* `Papers.arxiv_2504_10062.IsInterpErrorMaxSetting`,
  `Papers.arxiv_2504_10062.subintervalError`,
  `Papers.arxiv_2504_10062.imagUniformError_eq_max_eps`: interpolatory setting `(2.9a)`–`(2.9c)`,
  subinterval maximal errors `(2.10)`, and uniform error identity `(2.11)`.
* `Papers.arxiv_2504_10062.isImagUnitary_of_interp`,
  `Papers.arxiv_2504_10062.eq_unitaryBestApproximant_of_interp_best_nodes`: unitarity of
  `(n, n)`-rational interpolants and uniqueness when interpolating at the best-approximant nodes.
* `Papers.arxiv_2504_10062.prop_symmetry`,
  `Papers.arxiv_2504_10062.abs_eval_neg_imag_eq_of_isImagSymmetric`,
  `Papers.arxiv_2504_10062.exists_mirrored_max_nodes_of_isImagSymmetric`: symmetry from mirrored
  interpolation nodes, even approximation error `(2.13)`, and mirrored extremizers `(2.14)`.
* `Papers.arxiv_2504_10062.uniformityError`,
  `Papers.arxiv_2504_10062.cor_errsandwich_bounds`,
  `Papers.arxiv_2504_10062.cor_errsandwich_tendsto`: error in uniformity `(2.15)`, sandwich and
  relative-distance bounds `(2.16)`–`(2.17)`, and convergence as `δ_j → 0` `(2.18)`.

## Source correspondence

`manuscript.tex`:
* Proposition `\label{prop:ValleePoussin}` (`(2.7)`–`(2.8)`):
  `Papers.arxiv_2504_10062.prop_ValleePoussin`.
* Eqs. `(2.9)`–`(2.11)` & L386/L388: `Papers.arxiv_2504_10062.IsInterpErrorMaxSetting`,
  `Papers.arxiv_2504_10062.subintervalError`,
  `Papers.arxiv_2504_10062.imagUniformError_eq_max_eps`,
  `Papers.arxiv_2504_10062.isImagUnitary_of_interp`,
  `Papers.arxiv_2504_10062.eq_unitaryBestApproximant_of_interp_best_nodes`,
  `Papers.arxiv_2504_10062.exists_isInterpErrorMaxSetting_bestApproximant`.
* Proposition `\label{prop:symmetry}` (`(2.12)`–`(2.14)`):
  `Papers.arxiv_2504_10062.prop_symmetry`,
  `Papers.arxiv_2504_10062.abs_eval_neg_imag_eq_of_isImagSymmetric`,
  `Papers.arxiv_2504_10062.exists_mirrored_max_nodes_of_isImagSymmetric`.
* Eq. `(2.15)` & Corollary `\label{cor:errsandwich}` (`(2.16)`–`(2.18)`):
  `Papers.arxiv_2504_10062.uniformityError`,
  `Papers.arxiv_2504_10062.cor_errsandwich_bounds`,
  `Papers.arxiv_2504_10062.cor_errsandwich_tendsto`.

## Formalization Notes

None (the missing factor `\omega` in `e^{i \eta_j}` on `(2.9c)` L369–371 and L473 is an obvious
typographic misprint resolved unambiguously by `(2.10)` and `(2.11)`).
-/

public section

namespace Papers.arxiv_2504_10062

open scoped Polynomial Real

/-! ### Proposition `prop:ValleePoussin` -/

/-- **Proposition `prop:ValleePoussin`** (`(2.7)` and `(2.8)`): for `ω ∈ (0, (n + 1) π)` and
`r ∈ unitaryRatSet n` with `imagUniformError ω r < 2`, any `2n + 2` alternating phase-error
points `τ` yield lower bounds for both `maxPhaseError ω r̃` and `imagUniformError ω r̃`. -/
theorem prop_ValleePoussin {n : ℕ} {ω : ℝ} (hω0 : 0 < ω) (hω_lt : ω < (n + 1 : ℝ) * Real.pi)
    {r : RatFunc ℂ} (hr : r ∈ RatFunc.unitaryRatSet n)
    (hlt : RatFunc.imagUniformError ω r < 2) (τ : Fin (2 * n + 2) → ℝ)
    (halt : RatFunc.IsAlternatingPhasePoints n ω r τ) :
    Finset.univ.inf' Finset.univ_nonempty (fun j ↦ |RatFunc.phaseFun r (τ j) - ω * τ j|) ≤
      RatFunc.maxPhaseError ω (RatFunc.unitaryBestApproximant n ω) ∧
    Finset.univ.inf' Finset.univ_nonempty
        (fun j ↦ ‖r.eval (RingHom.id ℂ) (Complex.I * τ j) - Complex.exp (Complex.I * ω * τ j)‖) ≤
      RatFunc.imagUniformError ω (RatFunc.unitaryBestApproximant n ω) := by
  refine ⟨RatFunc.le_maxPhaseError_of_alternating_phase hr
      (RatFunc.unitaryBestApproximant_mem_unitaryRatSet n ω) halt, ?_⟩
  rw [RatFunc.imagUniformError_unitaryBestApproximant]
  exact RatFunc.le_unitaryBestError_of_alternating_phase hω0.le hω_lt hr hlt halt

/-! ### Interpolatory Setting and Subinterval Maximal Errors (`(2.9)`–`(2.11)`) -/

/-- Subinterval maximal error `ε_k = ‖r(i η_k) - exp(i ω η_k)‖` (Equation `(2.10)`). -/
noncomputable def subintervalError (n : ℕ) (ω : ℝ) (r : RatFunc ℂ)
    (η : Fin (2 * n + 2) → ℝ) (k : Fin (2 * n + 2)) : ℝ :=
  ‖r.eval (RingHom.id ℂ) (Complex.I * η k) - Complex.exp (Complex.I * ω * η k)‖

/-- Definitional unfolding of `subintervalError`. -/
theorem subintervalError_def (n : ℕ) (ω : ℝ) (r : RatFunc ℂ)
    (η : Fin (2 * n + 2) → ℝ) (k : Fin (2 * n + 2)) :
    subintervalError n ω r η k =
      ‖r.eval (RingHom.id ℂ) (Complex.I * η k) - Complex.exp (Complex.I * ω * η k)‖ := by rfl

/-- Pointwise nonnegativity of `subintervalError`. -/
theorem subintervalError_nonneg (n : ℕ) (ω : ℝ) (r : RatFunc ℂ)
    (η : Fin (2 * n + 2) → ℝ) (k : Fin (2 * n + 2)) :
    0 ≤ subintervalError n ω r η k :=
  norm_nonneg _

/-- Any `(n, n)`-rational function interpolating `x ↦ exp(i ω x)` at `2n + 1` distinct real
nodes belongs to `RatFunc.unitaryRatSet n` (L388). -/
theorem isImagUnitary_of_interp {n : ℕ} {ω : ℝ} {r : RatFunc ℂ}
    (hr_num : r.num.natDegree ≤ n) (hr_den : r.denom.natDegree ≤ n)
    {x : Fin (2 * n + 1) → ℝ} (hx_inj : Function.Injective x)
    (hinterp : ∀ j : Fin (2 * n + 1),
      r.eval (RingHom.id ℂ) (Complex.I * x j) = Complex.exp (Complex.I * ω * x j)) :
    r ∈ RatFunc.unitaryRatSet n := by
  have hd : ∀ j : Fin (2 * n + 1), r.denom.eval (Complex.I * x j) ≠ 0 := fun j h0 ↦ by
    have hev := hinterp j
    rw [RatFunc.eval_eq_zero_of_eval₂_denom_eq_zero (by simpa using h0)] at hev
    exact (Complex.exp_ne_zero _).symm hev
  exact RatFunc.isImagUnitary_of_interp_exp_imag hr_num hr_den hx_inj hd hinterp

/-- Interpolatory error-maximization setting `(2.9a)`–`(2.9c)`: `r` is an `(n, n)`-rational
function interpolating `exp(i ω ·)` at strictly increasing nodes `x_j ∈ (-1, 1)`, interlaced
with `η_k ∈ [-1, 1]` realizing the approximation error supremum on each subinterval. -/
def IsInterpErrorMaxSetting (n : ℕ) (ω : ℝ) (r : RatFunc ℂ)
    (x : Fin (2 * n + 1) → ℝ) (η : Fin (2 * n + 2) → ℝ) : Prop :=
  r.num.natDegree ≤ n ∧
  r.denom.natDegree ≤ n ∧
  StrictMono x ∧
  (∀ j : Fin (2 * n + 1), x j ∈ Set.Ioo (-1 : ℝ) 1) ∧
  (∀ j : Fin (2 * n + 1),
    r.eval (RingHom.id ℂ) (Complex.I * x j) = Complex.exp (Complex.I * ω * x j)) ∧
  (-1 ≤ η 0) ∧
  (η (Fin.last (2 * n + 1)) ≤ 1) ∧
  (∀ j : Fin (2 * n + 1), η j.castSucc < x j ∧ x j < η j.succ) ∧
  (∀ t ∈ Set.Ico (-1 : ℝ) (x 0),
    ‖r.eval (RingHom.id ℂ) (Complex.I * t) - Complex.exp (Complex.I * ω * t)‖ ≤
      subintervalError n ω r η 0) ∧
  (∀ j : Fin (2 * n), ∀ t ∈ Set.Ioo (x j.castSucc) (x j.succ),
    ‖r.eval (RingHom.id ℂ) (Complex.I * t) - Complex.exp (Complex.I * ω * t)‖ ≤
      subintervalError n ω r η ⟨j.1 + 1, by omega⟩) ∧
  (∀ t ∈ Set.Ioc (x (Fin.last (2 * n))) 1,
    ‖r.eval (RingHom.id ℂ) (Complex.I * t) - Complex.exp (Complex.I * ω * t)‖ ≤
      subintervalError n ω r η (Fin.last (2 * n + 1)))

@[simp]
theorem isInterpErrorMaxSetting_iff (n : ℕ) (ω : ℝ) (r : RatFunc ℂ)
    (x : Fin (2 * n + 1) → ℝ) (η : Fin (2 * n + 2) → ℝ) :
    IsInterpErrorMaxSetting n ω r x η ↔
      r.num.natDegree ≤ n ∧
      r.denom.natDegree ≤ n ∧
      StrictMono x ∧
      (∀ j : Fin (2 * n + 1), x j ∈ Set.Ioo (-1 : ℝ) 1) ∧
      (∀ j : Fin (2 * n + 1),
        r.eval (RingHom.id ℂ) (Complex.I * x j) = Complex.exp (Complex.I * ω * x j)) ∧
      (-1 ≤ η 0) ∧
      (η (Fin.last (2 * n + 1)) ≤ 1) ∧
      (∀ j : Fin (2 * n + 1), η j.castSucc < x j ∧ x j < η j.succ) ∧
      (∀ t ∈ Set.Ico (-1 : ℝ) (x 0),
        ‖r.eval (RingHom.id ℂ) (Complex.I * t) - Complex.exp (Complex.I * ω * t)‖ ≤
          subintervalError n ω r η 0) ∧
      (∀ j : Fin (2 * n), ∀ t ∈ Set.Ioo (x j.castSucc) (x j.succ),
        ‖r.eval (RingHom.id ℂ) (Complex.I * t) - Complex.exp (Complex.I * ω * t)‖ ≤
          subintervalError n ω r η ⟨j.1 + 1, by omega⟩) ∧
      (∀ t ∈ Set.Ioc (x (Fin.last (2 * n))) 1,
        ‖r.eval (RingHom.id ℂ) (Complex.I * t) - Complex.exp (Complex.I * ω * t)‖ ≤
          subintervalError n ω r η (Fin.last (2 * n + 1))) :=
  Iff.rfl

/-- Rational function in `IsInterpErrorMaxSetting` belongs to `RatFunc.unitaryRatSet n`. -/
theorem IsInterpErrorMaxSetting.mem_unitaryRatSet {n : ℕ} {ω : ℝ} {r : RatFunc ℂ}
    {x : Fin (2 * n + 1) → ℝ} {η : Fin (2 * n + 2) → ℝ}
    (h : IsInterpErrorMaxSetting n ω r x η) : r ∈ RatFunc.unitaryRatSet n := by
  rcases h with ⟨hn, hd, hx_mono, _, hinterp, _⟩
  exact isImagUnitary_of_interp hn hd hx_mono.injective hinterp

/-- Rational function in `IsInterpErrorMaxSetting` is imaginary-axis unitary. -/
theorem IsInterpErrorMaxSetting.isImagUnitary {n : ℕ} {ω : ℝ} {r : RatFunc ℂ}
    {x : Fin (2 * n + 1) → ℝ} {η : Fin (2 * n + 2) → ℝ}
    (h : IsInterpErrorMaxSetting n ω r x η) : r.IsImagUnitary :=
  (RatFunc.mem_unitaryRatSet_iff.mp h.mem_unitaryRatSet).2.2

/-- Strict monotonicity of the subinterval maximizers `η` in `IsInterpErrorMaxSetting`. -/
theorem IsInterpErrorMaxSetting.strictMono_eta {n : ℕ} {ω : ℝ} {r : RatFunc ℂ}
    {x : Fin (2 * n + 1) → ℝ} {η : Fin (2 * n + 2) → ℝ}
    (h : IsInterpErrorMaxSetting n ω r x η) : StrictMono η := by
  have hinter := h.2.2.2.2.2.2.2.1
  have hstep : ∀ k : Fin (2 * n + 1), η k.castSucc < η k.succ := fun k ↦
    (hinter k).1.trans (hinter k).2
  intro a b hab
  have hind : ∀ d : ℕ, ∀ i : ℕ, (hi : i + d < 2 * n + 2) → d > 0 →
      η ⟨i, by omega⟩ < η ⟨i + d, hi⟩ := by
    intro d
    induction d with
    | zero => intro _ _ hd; omega
    | succ d ih =>
        intro i hi _
        rcases eq_or_ne d 0 with rfl | hd
        · exact hstep ⟨i, by omega⟩
        · have h1 := ih i (by omega) (Nat.pos_of_ne_zero hd)
          have h2 := hstep ⟨i + d, by omega⟩
          exact h1.trans h2
  have hlt : a.1 < b.1 := Fin.lt_def.mp hab
  have hdiff : b.1 = a.1 + (b.1 - a.1) := (Nat.add_sub_cancel' hlt.le).symm
  have hres := hind (b.1 - a.1) a.1 (by omega) (by omega)
  convert hres using 2
  ext; exact hdiff

/-- Every subinterval maximizer `η k` lies in `[-1, 1]`. -/
theorem IsInterpErrorMaxSetting.eta_mem_Icc {n : ℕ} {ω : ℝ} {r : RatFunc ℂ}
    {x : Fin (2 * n + 1) → ℝ} {η : Fin (2 * n + 2) → ℝ}
    (h : IsInterpErrorMaxSetting n ω r x η) (k : Fin (2 * n + 2)) :
    η k ∈ Set.Icc (-1 : ℝ) 1 := by
  have hm := h.strictMono_eta.monotone
  exact ⟨h.2.2.2.2.2.1.trans (hm (Fin.zero_le k)),
    (hm (Fin.le_last k)).trans h.2.2.2.2.2.2.1⟩

/-- **Equation `(2.11)`**: in the interpolatory error-maximization setting, `imagUniformError ω r`
equals the maximum of the subinterval maxima `ε_k = subintervalError n ω r η k`. -/
theorem imagUniformError_eq_max_eps {n : ℕ} {ω : ℝ} {r : RatFunc ℂ}
    {x : Fin (2 * n + 1) → ℝ} {η : Fin (2 * n + 2) → ℝ}
    (h : IsInterpErrorMaxSetting n ω r x η) :
    RatFunc.imagUniformError ω r =
      Finset.univ.sup' Finset.univ_nonempty (subintervalError n ω r η) := by
  have hu := h.isImagUnitary
  refine le_antisymm ?_ ?_
  · rw [hu.imagUniformError_le_iff]
    intro t ht
    classical
    let S : Finset (Fin (2 * n + 1)) := Finset.univ.filter (fun j ↦ t ≤ x j)
    by_cases hS : S.Nonempty
    · set j₀ : Fin (2 * n + 1) := S.min' hS
      have htj : t ≤ x j₀ := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
      rcases eq_or_lt_of_le htj with ht_eq | ht_lt
      · have hinterp := h.2.2.2.2.1 j₀
        rw [ht_eq, hinterp, sub_self, norm_zero]
        exact le_trans (subintervalError_nonneg n ω r η 0)
          (Finset.le_sup' (subintervalError n ω r η) (Finset.mem_univ 0))
      · rcases Nat.eq_zero_or_pos j₀.1 with hj0 | hj_pos
        · have hj0' : j₀ = 0 := Fin.ext hj0
          rw [hj0'] at ht_lt
          exact (h.2.2.2.2.2.2.2.2.1 t ⟨ht.1, ht_lt⟩).trans
            (Finset.le_sup' (subintervalError n ω r η) (Finset.mem_univ 0))
        · let j' : Fin (2 * n) := ⟨j₀.1 - 1, by omega⟩
          have hj'_lt : j'.castSucc < j₀ := Fin.lt_def.mpr (by dsimp [j']; omega)
          have hj'_not : j'.castSucc ∉ S := fun hm ↦
            not_lt.mpr (Finset.min'_le S j'.castSucc hm) hj'_lt
          have hxt : x j'.castSucc < t := by
            by_contra! hle
            exact hj'_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
          have hj'_succ : j'.succ = j₀ := Fin.ext (by dsimp [j']; omega)
          have ht_in : t ∈ Set.Ioo (x j'.castSucc) (x j'.succ) := ⟨hxt, hj'_succ ▸ ht_lt⟩
          exact (h.2.2.2.2.2.2.2.2.2.1 j' t ht_in).trans
            (Finset.le_sup' (subintervalError n ω r η)
              (Finset.mem_univ (⟨j'.1 + 1, by omega⟩ : Fin (2 * n + 2))))
    · have hgt_all : ∀ j : Fin (2 * n + 1), x j < t := fun j ↦ by
        by_contra! hle
        exact hS ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hle⟩⟩
      have ht_in : t ∈ Set.Ioc (x (Fin.last (2 * n))) 1 := ⟨hgt_all _, ht.2⟩
      exact (h.2.2.2.2.2.2.2.2.2.2 t ht_in).trans
        (Finset.le_sup' (subintervalError n ω r η) (Finset.mem_univ _))
  · refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
    exact hu.norm_sub_exp_le_imagUniformError (h.eta_mem_Icc k)

/-- If `r` has degree at most `(n, n)` and interpolates `exp(i ω ·)` at the interpolation nodes
of `RatFunc.unitaryBestApproximant n ω`, then `r` equals the unitary best approximant (L386). -/
theorem eq_unitaryBestApproximant_of_interp_best_nodes {n : ℕ} {ω : ℝ} {r rBest : RatFunc ℂ}
    (hr_num : r.num.natDegree ≤ n) (hr_den : r.denom.natDegree ≤ n)
    (hrBest : rBest = RatFunc.unitaryBestApproximant n ω)
    {x : Fin (2 * n + 1) → ℝ} (hx : StrictMono x)
    (hx_best : ∀ j : Fin (2 * n + 1),
      rBest.eval (RingHom.id ℂ) (Complex.I * x j) = Complex.exp (Complex.I * ω * x j))
    (hx_r : ∀ j : Fin (2 * n + 1),
      r.eval (RingHom.id ℂ) (Complex.I * x j) = Complex.exp (Complex.I * ω * x j)) :
    r = rBest := by
  have hu : r ∈ RatFunc.unitaryRatSet n := isImagUnitary_of_interp hr_num hr_den hx.injective hx_r
  have hr_u := (RatFunc.mem_unitaryRatSet_iff.mp hu).2.2
  have hrb_mem : rBest ∈ RatFunc.unitaryRatSet n :=
    hrBest ▸ RatFunc.unitaryBestApproximant_mem_unitaryRatSet n ω
  have hrb_u := (RatFunc.mem_unitaryRatSet_iff.mp hrb_mem).2.2
  exact RatFunc.eq_of_eval_imag_eq hr_num hr_den
    (RatFunc.mem_unitaryRatSet_iff.mp hrb_mem).1 (RatFunc.mem_unitaryRatSet_iff.mp hrb_mem).2.1
    hx.injective (fun j ↦ hr_u.denom_eval_imag_ne_zero _)
    (fun j ↦ hrb_u.denom_eval_imag_ne_zero _) fun j ↦ by rw [hx_r j, hx_best j]

/-- For `0 < ω < (n + 1) π`, `RatFunc.unitaryBestApproximant n ω` together with its equioscillating
extrema and interlaced interpolation nodes satisfies `IsInterpErrorMaxSetting`. -/
theorem exists_isInterpErrorMaxSetting_bestApproximant (n : ℕ) {ω : ℝ} (hω0 : 0 < ω)
    (hω_lt : ω < (n + 1 : ℝ) * Real.pi) :
    ∃ (x : Fin (2 * n + 1) → ℝ) (η : Fin (2 * n + 2) → ℝ),
      IsInterpErrorMaxSetting n ω (RatFunc.unitaryBestApproximant n ω) x η ∧
      (∀ j : Fin (2 * n + 1), x (Fin.rev j) = -x j) ∧
      (∀ k : Fin (2 * n + 2), η (Fin.rev k) = -η k) := by
  set rBest := RatFunc.unitaryBestApproximant n ω
  have hrBest := RatFunc.unitaryBestApproximant_mem_unitaryRatSet n ω
  have huBest := RatFunc.unitaryBestApproximant_isImagUnitary n ω
  have hlt : RatFunc.imagUniformError ω rBest < 2 := unitaryBestApproximant_submaximal hω0.le hω_lt
  have hsym := RatFunc.unitaryBestApproximant_isImagSymmetric n hω0.le hω_lt
  obtain ⟨η, heq⟩ := RatFunc.unitaryBestApproximant_equioscillating n hω0 hω_lt
  obtain ⟨x, hx_inter, hx_int, hx_sym⟩ :=
    RatFunc.exists_symmetric_interp_nodes hω0 hrBest hsym hlt heq
  have heq' := heq
  rw [RatFunc.isUnitaryPhaseEquioscillating_def] at heq'
  have hx_mono : StrictMono x := fun a b hab ↦ by
    have ha := (hx_inter a).2
    have hb := (hx_inter b).1
    have hle : a.succ ≤ b.castSucc := hab
    exact ha.trans_le ((heq'.1.monotone hle).trans hb.le)
  have hx_Ioo : ∀ j : Fin (2 * n + 1), x j ∈ Set.Ioo (-1 : ℝ) 1 := fun j ↦
    ⟨(heq'.2.1 j.castSucc).1.trans_lt (hx_inter j).1,
      (hx_inter j).2.trans_le (heq'.2.1 j.succ).2⟩
  have hmax_all : ∀ (k : Fin (2 * n + 2)) (t : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 →
      ‖rBest.eval (RingHom.id ℂ) (Complex.I * t) - Complex.exp (Complex.I * ω * t)‖ ≤
        subintervalError n ω rBest η k := fun k t ht ↦ by
    rw [subintervalError_def, heq.norm_sub_exp_at_eq huBest hlt k]
    exact huBest.norm_sub_exp_le_imagUniformError ht
  refine ⟨x, η, ?_, hx_sym,
    RatFunc.isUnitaryPhaseEquioscillating_sym_mirrored hω0 hrBest hsym hlt heq⟩
  refine ⟨(RatFunc.mem_unitaryRatSet_iff.mp hrBest).1,
    (RatFunc.mem_unitaryRatSet_iff.mp hrBest).2.1, hx_mono, hx_Ioo, hx_int,
    (heq'.2.1 0).1, (heq'.2.1 (Fin.last _)).2, hx_inter,
    fun t ht ↦ hmax_all 0 t ⟨ht.1, ht.2.le.trans (hx_Ioo 0).2.le⟩,
    fun j t ht ↦ hmax_all ⟨j.1 + 1, by omega⟩ t
      ⟨(hx_Ioo j.castSucc).1.le.trans ht.1.le, ht.2.le.trans (hx_Ioo j.succ).2.le⟩,
    fun t ht ↦ hmax_all (Fin.last _) t ⟨(hx_Ioo _).1.le.trans ht.1.le, ht.2⟩⟩

/-! ### Symmetry (`prop:symmetry`, `(2.12)`–`(2.14)`) -/

/-- **Proposition `prop:symmetry`** (strengthened without assuming non-degeneracy): if an
`(n, n)`-rational function `r` interpolates `x ↦ exp(i ω x)` at mirrored strictly increasing
nodes `x (Fin.rev j) = -x j`, then `r` is imaginary-axis symmetric (`r(-z)⁻¹ = r(z)`). -/
theorem prop_symmetry {n : ℕ} {ω : ℝ} {r : RatFunc ℂ}
    (hr_num : r.num.natDegree ≤ n) (hr_den : r.denom.natDegree ≤ n)
    {x : Fin (2 * n + 1) → ℝ} (hx_mono : StrictMono x)
    (hx_sym : ∀ j : Fin (2 * n + 1), x (Fin.rev j) = -x j)
    (hinterp : ∀ j : Fin (2 * n + 1),
      r.eval (RingHom.id ℂ) (Complex.I * x j) = Complex.exp (Complex.I * ω * x j)) :
    r.IsImagSymmetric := by
  have hr : r ∈ RatFunc.unitaryRatSet n :=
    isImagUnitary_of_interp hr_num hr_den hx_mono.injective hinterp
  have hu : r.IsImagUnitary := (RatFunc.mem_unitaryRatSet_iff.mp hr).2.2
  set s : RatFunc ℂ := RatFunc.scaleReal (-1) r
  have hs : s ∈ RatFunc.unitaryRatSet n := RatFunc.scaleReal_mem_unitaryRatSet (-1) hr
  have hsu : s.IsImagUnitary := (RatFunc.mem_unitaryRatSet_iff.mp hs).2.2
  set rRev : RatFunc ℂ := s⁻¹
  have hrRev : rRev ∈ RatFunc.unitaryRatSet n := RatFunc.IsImagUnitary.inv_mem_unitaryRatSet hs
  have hrRev_u : rRev.IsImagUnitary := (RatFunc.mem_unitaryRatSet_iff.mp hrRev).2.2
  have hRev_interp : ∀ j : Fin (2 * n + 1),
      rRev.eval (RingHom.id ℂ) (Complex.I * x j) = r.eval (RingHom.id ℂ) (Complex.I * x j) := by
    intro j
    rw [show rRev = s⁻¹ from rfl, hsu.eval_inv_imag (x j)]
    have h1 : s.eval (RingHom.id ℂ) (Complex.I * x j) =
        r.eval (RingHom.id ℂ) (Complex.I * ((-x j : ℝ) : ℂ)) := by
      simpa [s] using RatFunc.scaleReal_eval_imag (c := -1) hu (x j)
    have hneg : (-x j : ℝ) = x (Fin.rev j) := (hx_sym j).symm
    rw [h1, hneg, hinterp (Fin.rev j), hinterp j, hx_sym j]
    rw [← Complex.exp_neg]
    congr 1
    push_cast
    ring
  have hEq : rRev = r := RatFunc.eq_of_eval_imag_eq
    (RatFunc.mem_unitaryRatSet_iff.mp hrRev).1 (RatFunc.mem_unitaryRatSet_iff.mp hrRev).2.1
    hr_num hr_den hx_mono.injective (fun j ↦ hrRev_u.denom_eval_imag_ne_zero _)
    (fun j ↦ hu.denom_eval_imag_ne_zero _) hRev_interp
  rw [RatFunc.isImagSymmetric_def]
  have hs_div : s =
      algebraMap ℂ[X] (RatFunc ℂ) (r.num.comp (-Polynomial.X)) /
        algebraMap ℂ[X] (RatFunc ℂ) (r.denom.comp (-Polynomial.X)) := by
    simp [s, RatFunc.scaleReal_def]
  have hrRev_div : rRev =
      algebraMap ℂ[X] (RatFunc ℂ) (r.denom.comp (-Polynomial.X)) /
        algebraMap ℂ[X] (RatFunc ℂ) (r.num.comp (-Polynomial.X)) := by
    change s⁻¹ = _
    rw [hs_div, inv_div]
  have hnum_neg0 : r.num.comp (-Polynomial.X) ≠ 0 := fun h0 ↦ hu.num_eval_imag_ne_zero 0 (by
    have h1 := congrArg (fun p : ℂ[X] ↦ p.eval 0) h0
    simpa using h1)
  have hdiv : algebraMap ℂ[X] (RatFunc ℂ) (r.denom.comp (-Polynomial.X)) /
        algebraMap ℂ[X] (RatFunc ℂ) (r.num.comp (-Polynomial.X)) =
      algebraMap ℂ[X] (RatFunc ℂ) r.num / algebraMap ℂ[X] (RatFunc ℂ) r.denom := by
    rw [← hrRev_div, hEq, RatFunc.num_div_denom]
  have hcross := (div_eq_div_iff (RatFunc.algebraMap_ne_zero hnum_neg0)
    (RatFunc.algebraMap_ne_zero r.denom_ne_zero)).mp hdiv
  rw [← map_mul, ← map_mul] at hcross
  have hpoly := FaithfulSMul.algebraMap_injective ℂ[X] (RatFunc ℂ) hcross
  linear_combination -hpoly

/-- Center-node vanishing for mirrored `2n + 1` nodes (`x_{n+1} = 0` in `(2.12)`). -/
theorem mirrored_mid_eq_zero {n : ℕ} {x : Fin (2 * n + 1) → ℝ}
    (hx_sym : ∀ j : Fin (2 * n + 1), x (Fin.rev j) = -x j) :
    x ⟨n, by omega⟩ = 0 := by
  have hrev : Fin.rev (⟨n, by omega⟩ : Fin (2 * n + 1)) = ⟨n, by omega⟩ := by
    ext; simp; omega
  have h1 := hx_sym ⟨n, by omega⟩
  rw [hrev] at h1
  linarith

/-- **Equation `(2.13)`**: for any symmetric imaginary-axis unitary rational function, the
approximation error `x ↦ ‖r(i x) - exp(i ω x)‖` is an even function on `ℝ`. -/
theorem abs_eval_neg_imag_eq_of_isImagSymmetric {r : RatFunc ℂ}
    (hu : r.IsImagUnitary) (hsym : r.IsImagSymmetric) (ω x : ℝ) :
    ‖r.eval (RingHom.id ℂ) (Complex.I * (-x : ℝ)) -
        Complex.exp (Complex.I * ω * (-x : ℝ))‖ =
      ‖r.eval (RingHom.id ℂ) (Complex.I * x) - Complex.exp (Complex.I * ω * x)‖ := by
  have hstar_r := hsym.star_eval_neg_imag hu x
  have hstar_e :
      star (Complex.exp (Complex.I * ω * (-x : ℝ))) = Complex.exp (Complex.I * ω * x) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  calc ‖r.eval (RingHom.id ℂ) (Complex.I * (-x : ℝ)) - Complex.exp (Complex.I * ω * (-x : ℝ))‖
      = ‖star (r.eval (RingHom.id ℂ) (Complex.I * (-x : ℝ)) -
          Complex.exp (Complex.I * ω * (-x : ℝ)))‖ := (norm_star _).symm
    _ = ‖r.eval (RingHom.id ℂ) (Complex.I * x) - Complex.exp (Complex.I * ω * x)‖ := by
        rw [star_sub, hstar_r, hstar_e]

/-- **Equations `(2.14a)`–`(2.14b)`**: in the interpolatory error-maximization setting with
mirrored nodes `x (Fin.rev j) = -x j` and symmetric `r`, one can choose mirrored subinterval
maximizers `η' (Fin.rev k) = -η' k` preserving `IsInterpErrorMaxSetting` and satisfying
`ε (Fin.rev k) = ε k`. -/
theorem exists_mirrored_max_nodes_of_isImagSymmetric {n : ℕ} {ω : ℝ} {r : RatFunc ℂ}
    {x : Fin (2 * n + 1) → ℝ} {η : Fin (2 * n + 2) → ℝ}
    (hset : IsInterpErrorMaxSetting n ω r x η)
    (hsym_x : ∀ j : Fin (2 * n + 1), x (Fin.rev j) = -x j)
    (hsym_r : r.IsImagSymmetric) :
    ∃ η' : Fin (2 * n + 2) → ℝ,
      IsInterpErrorMaxSetting n ω r x η' ∧
      (∀ k : Fin (2 * n + 2), η' (Fin.rev k) = -η' k) ∧
      (∀ k : Fin (2 * n + 2),
        subintervalError n ω r η' (Fin.rev k) = subintervalError n ω r η' k) := by
  have hu := hset.isImagUnitary
  have heven := abs_eval_neg_imag_eq_of_isImagSymmetric hu hsym_r ω
  let η' : Fin (2 * n + 2) → ℝ := fun k ↦ if k.1 ≤ n then η k else -η (Fin.rev k)
  have hη'_le : ∀ k : Fin (2 * n + 2), k.1 ≤ n → η' k = η k := fun k hk ↦ by
    dsimp [η']; split_ifs; rfl
  have hη'_gt : ∀ k : Fin (2 * n + 2), n < k.1 → η' k = -η (Fin.rev k) := fun k hk ↦ by
    dsimp [η']; split_ifs with hle
    · omega
    · rfl
  have hη'_sym : ∀ k : Fin (2 * n + 2), η' (Fin.rev k) = -η' k := fun k ↦ by
    by_cases hk : k.1 ≤ n
    · have hrev_gt : n < (Fin.rev k).1 := by simp; omega
      rw [hη'_gt (Fin.rev k) hrev_gt, hη'_le k hk, Fin.rev_rev]
    · have hk_gt : n < k.1 := not_le.mp hk
      have hrev_le : (Fin.rev k).1 ≤ n := by simp; omega
      rw [hη'_le (Fin.rev k) hrev_le, hη'_gt k hk_gt, neg_neg]
  have hε_sym : ∀ k : Fin (2 * n + 2),
      subintervalError n ω r η' (Fin.rev k) = subintervalError n ω r η' k := fun k ↦ by
    rw [subintervalError_def, subintervalError_def, hη'_sym k]
    exact heven (η' k)
  have hη'_neg_err : ∀ k : Fin (2 * n + 2), n < k.1 →
      subintervalError n ω r η' k = subintervalError n ω r η (Fin.rev k) := fun k hk ↦ by
    rw [subintervalError_def, subintervalError_def, hη'_gt k hk]
    exact heven (η (Fin.rev k))
  have hmid0 : x ⟨n, by omega⟩ = 0 := mirrored_mid_eq_zero hsym_x
  have hinter : ∀ j : Fin (2 * n + 1), η' j.castSucc < x j ∧ x j < η' j.succ := fun j ↦ by
    have hj := hset.2.2.2.2.2.2.2.1
    by_cases hj_lt : j.1 < n
    · have hc : j.castSucc.1 ≤ n := by simp; omega
      have hs : j.succ.1 ≤ n := by simp; omega
      rw [hη'_le j.castSucc hc, hη'_le j.succ hs]
      exact hj j
    · by_cases hj_eq : j.1 = n
      · have hc : j.castSucc.1 ≤ n := by simp; omega
        have hs : n < j.succ.1 := by simp; omega
        have hrev_s : Fin.rev j.succ = j.castSucc := by ext; simp; omega
        have hj_mid : j = ⟨n, by omega⟩ := Fin.ext hj_eq
        have hx0 : x j = 0 := by rw [hj_mid, hmid0]
        have hη_lt0 : η j.castSucc < 0 := by linarith [(hj j).1]
        rw [hη'_le j.castSucc hc, hη'_gt j.succ hs, hrev_s, hx0]
        exact ⟨hη_lt0, by linarith⟩
      · have hj_gt : n < j.1 := by omega
        have hc : n < j.castSucc.1 := by simp; omega
        have hs : n < j.succ.1 := by simp; omega
        have hrev_c : Fin.rev j.castSucc = (Fin.rev j).succ := by ext; simp; omega
        have hrev_s : Fin.rev j.succ = (Fin.rev j).castSucc := by ext; simp
        have h1 := hj (Fin.rev j)
        have hsym_j := hsym_x j
        rw [hη'_gt j.castSucc hc, hη'_gt j.succ hs, hrev_c, hrev_s]
        exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
  refine ⟨η', ⟨hset.1, hset.2.1, hset.2.2.1, hset.2.2.2.1, hset.2.2.2.2.1, ?_, ?_, hinter,
      ?_, ?_, ?_⟩, hη'_sym, hε_sym⟩
  · rw [hη'_le 0 (Nat.zero_le n)]
    exact hset.2.2.2.2.2.1
  · have hlast_eq : η' (Fin.last (2 * n + 1)) = -η' 0 := by
      rw [← Fin.rev_zero]; exact hη'_sym 0
    rw [hlast_eq, hη'_le 0 (Nat.zero_le n)]
    linarith [hset.2.2.2.2.2.1]
  · intro t ht
    rw [subintervalError_def, hη'_le 0 (Nat.zero_le n)]
    exact hset.2.2.2.2.2.2.2.2.1 t ht
  · intro j t ht
    let k : Fin (2 * n + 2) := ⟨j.1 + 1, by omega⟩
    change _ ≤ subintervalError n ω r η' k
    by_cases hk : k.1 ≤ n
    · rw [subintervalError_def, hη'_le k hk]
      exact hset.2.2.2.2.2.2.2.2.2.1 j t ht
    · have hk_gt : n < k.1 := not_le.mp hk
      rw [hη'_neg_err k hk_gt]
      have hn_pos : 0 < 2 * n := by have := j.isLt; omega
      let j' : Fin (2 * n) := Fin.rev j
      have hk_rev : Fin.rev k = ⟨j'.1 + 1, by omega⟩ := by
        ext; dsimp [k, j']; simp; omega
      have hx_c : x j'.castSucc = -x j.succ := by
        have hrv : Fin.rev j.succ = j'.castSucc := by ext; dsimp [j']; simp
        rw [← hrv, hsym_x]
      have hx_s : x j'.succ = -x j.castSucc := by
        have hrv : Fin.rev j.castSucc = j'.succ := by
          ext; dsimp [j']; simp; omega
        rw [← hrv, hsym_x]
      have hnt_in : -t ∈ Set.Ioo (x j'.castSucc) (x j'.succ) := by
        rw [hx_c, hx_s]
        exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have herr_le := hset.2.2.2.2.2.2.2.2.2.1 j' (-t) hnt_in
      rw [hk_rev, ← heven t]
      exact herr_le
  · intro t ht
    have hlast_gt : n < (Fin.last (2 * n + 1) : Fin (2 * n + 2)).1 := by simp; omega
    rw [hη'_neg_err (Fin.last (2 * n + 1)) hlast_gt]
    have hrev_last : Fin.rev (Fin.last (2 * n + 1) : Fin (2 * n + 2)) = 0 := by ext; simp
    rw [hrev_last]
    have h0_eq : x 0 = -x (Fin.last (2 * n)) := by
      have hrv : Fin.rev (Fin.last (2 * n) : Fin (2 * n + 1)) = 0 := by ext; simp
      rw [← hrv, hsym_x]
    have hnt_in : -t ∈ Set.Ico (-1 : ℝ) (x 0) := by
      rw [h0_eq]
      exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have herr_le := hset.2.2.2.2.2.2.2.2.1 (-t) hnt_in
    rw [← heven t]
    exact herr_le

/-! ### Error in Uniformity and `cor:errsandwich` (`(2.15)`–`(2.18)`) -/

/-- Error in uniformity `δ = 1 - min_j ε_j / max_k ε_k` (Equation `(2.15)`). -/
noncomputable def uniformityError (n : ℕ) (ω : ℝ) (r : RatFunc ℂ)
    (η : Fin (2 * n + 2) → ℝ) : ℝ :=
  1 - Finset.univ.inf' Finset.univ_nonempty (subintervalError n ω r η) /
    Finset.univ.sup' Finset.univ_nonempty (subintervalError n ω r η)

/-- Definitional unfolding of `uniformityError`. -/
theorem uniformityError_def (n : ℕ) (ω : ℝ) (r : RatFunc ℂ)
    (η : Fin (2 * n + 2) → ℝ) :
    uniformityError n ω r η =
      1 - Finset.univ.inf' Finset.univ_nonempty (subintervalError n ω r η) /
        Finset.univ.sup' Finset.univ_nonempty (subintervalError n ω r η) := by rfl

/-- Any imaginary-axis unitary rational function has strictly positive uniform error when
`ω ≠ 0`. -/
theorem imagUniformError_pos_of_ne_zero {ω : ℝ} (hω : ω ≠ 0) {r : RatFunc ℂ}
    (hu : r.IsImagUnitary) : 0 < RatFunc.imagUniformError ω r := by
  by_contra! hle
  have h0 : RatFunc.imagUniformError ω r = 0 :=
    le_antisymm hle (RatFunc.imagUniformError_nonneg ω r)
  refine RatFunc.not_ratFunc_eval_imag_eq_exp hω r fun x hx ↦ ?_
  have hnorm : ‖r.eval (RingHom.id ℂ) (Complex.I * x) - Complex.exp (Complex.I * ω * x)‖ ≤ 0 :=
    h0 ▸ hu.norm_sub_exp_le_imagUniformError hx
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _)))

/-- The error in uniformity `uniformityError n ω r η` always lies in `[0, 1]`. -/
theorem uniformityError_nonneg_le_one (n : ℕ) (ω : ℝ) (r : RatFunc ℂ)
    (η : Fin (2 * n + 2) → ℝ) :
    0 ≤ uniformityError n ω r η ∧ uniformityError n ω r η ≤ 1 := by
  have hmin_nn : 0 ≤ Finset.univ.inf' Finset.univ_nonempty (subintervalError n ω r η) :=
    Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ subintervalError_nonneg n ω r η k
  have hmax_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (subintervalError n ω r η) :=
    (subintervalError_nonneg n ω r η 0).trans
      (Finset.le_sup' (subintervalError n ω r η) (Finset.mem_univ 0))
  have hle : Finset.univ.inf' Finset.univ_nonempty (subintervalError n ω r η) ≤
      Finset.univ.sup' Finset.univ_nonempty (subintervalError n ω r η) :=
    (Finset.inf'_le (subintervalError n ω r η) (Finset.mem_univ 0)).trans
      (Finset.le_sup' (subintervalError n ω r η) (Finset.mem_univ 0))
  rw [uniformityError_def]
  constructor
  · have hdiv : Finset.univ.inf' Finset.univ_nonempty (subintervalError n ω r η) /
        Finset.univ.sup' Finset.univ_nonempty (subintervalError n ω r η) ≤ 1 := by
      rcases eq_or_lt_of_le hmax_nn with hm0 | hm_pos
      · rw [← hm0, div_zero]; norm_num
      · exact (div_le_one hm_pos).mpr hle
    linarith
  · have hdiv_nn : 0 ≤ Finset.univ.inf' Finset.univ_nonempty (subintervalError n ω r η) /
        Finset.univ.sup' Finset.univ_nonempty (subintervalError n ω r η) :=
      div_nonneg hmin_nn hmax_nn
    linarith

/-- **Corollary `cor:errsandwich` (Equations `(2.16)` and `(2.17)`)**: in the interpolatory
error-maximization setting with `imagUniformError ω r < 2` and alternating phase errors at `η`,
the uniform error is positive, the best error is sandwiched between
`(1 - δ) ‖r - exp(ω·)‖` and `‖r - exp(ω·)‖`, and the relative error distance is at most `δ`. -/
theorem cor_errsandwich_bounds {n : ℕ} {ω : ℝ} (hω0 : 0 < ω)
    (hω_lt : ω < (n + 1 : ℝ) * Real.pi) {r : RatFunc ℂ}
    {x : Fin (2 * n + 1) → ℝ} {η : Fin (2 * n + 2) → ℝ}
    (hset : IsInterpErrorMaxSetting n ω r x η)
    (hlt : RatFunc.imagUniformError ω r < 2)
    (halt : RatFunc.IsAlternatingPhasePoints n ω r η) :
    0 < RatFunc.imagUniformError ω r ∧
    (1 - uniformityError n ω r η) * RatFunc.imagUniformError ω r ≤
      RatFunc.imagUniformError ω (RatFunc.unitaryBestApproximant n ω) ∧
    RatFunc.imagUniformError ω (RatFunc.unitaryBestApproximant n ω) ≤
      RatFunc.imagUniformError ω r ∧
    |RatFunc.imagUniformError ω r -
        RatFunc.imagUniformError ω (RatFunc.unitaryBestApproximant n ω)| /
      RatFunc.imagUniformError ω r ≤ uniformityError n ω r η := by
  have hr := hset.mem_unitaryRatSet
  have hu := hset.isImagUnitary
  have hpos : 0 < RatFunc.imagUniformError ω r := imagUniformError_pos_of_ne_zero hω0.ne' hu
  have hmax : RatFunc.imagUniformError ω r =
      Finset.univ.sup' Finset.univ_nonempty (subintervalError n ω r η) :=
    imagUniformError_eq_max_eps hset
  have hlhs : (1 - uniformityError n ω r η) * RatFunc.imagUniformError ω r =
      Finset.univ.inf' Finset.univ_nonempty (subintervalError n ω r η) := by
    rw [uniformityError_def, ← hmax]
    field_simp [hpos.ne']
    ring
  have hvp := (prop_ValleePoussin hω0 hω_lt hr hlt η halt).2
  have hlow : (1 - uniformityError n ω r η) * RatFunc.imagUniformError ω r ≤
      RatFunc.imagUniformError ω (RatFunc.unitaryBestApproximant n ω) := by
    rw [hlhs]
    simpa only [subintervalError_def] using hvp
  have hup : RatFunc.imagUniformError ω (RatFunc.unitaryBestApproximant n ω) ≤
      RatFunc.imagUniformError ω r := by
    rw [RatFunc.imagUniformError_unitaryBestApproximant]
    exact RatFunc.unitaryBestError_le_imagUniformError hr
  refine ⟨hpos, hlow, hup, ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hup), div_le_iff₀ hpos]
  linarith

/-- **Corollary `cor:errsandwich` (Equation `(2.18)`)**: if a sequence of interpolants `r_j`
satisfies the assumptions of `cor_errsandwich_bounds` and `δ_j → 0`, then `r_j` converges uniformly
along `i[-1, 1]` to `RatFunc.unitaryBestApproximant n ω`. -/
theorem cor_errsandwich_tendsto {n : ℕ} {ω : ℝ} (hω0 : 0 < ω)
    (hω_lt : ω < (n + 1 : ℝ) * Real.pi) {r : ℕ → RatFunc ℂ}
    {x : ℕ → Fin (2 * n + 1) → ℝ} {η : ℕ → Fin (2 * n + 2) → ℝ}
    (hset : ∀ j, IsInterpErrorMaxSetting n ω (r j) (x j) (η j))
    (hlt : ∀ j, RatFunc.imagUniformError ω (r j) < 2)
    (halt : ∀ j, RatFunc.IsAlternatingPhasePoints n ω (r j) (η j))
    (hdelta : Filter.Tendsto (fun j ↦ uniformityError n ω (r j) (η j)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun j ↦ RatFunc.imagUniformDist (r j) (RatFunc.unitaryBestApproximant n ω))
      Filter.atTop (nhds 0) := by
  have hdiff_lo : ∀ j : ℕ,
      RatFunc.imagUniformError ω (RatFunc.unitaryBestApproximant n ω) ≤
        RatFunc.imagUniformError ω (r j) := fun j ↦
    (cor_errsandwich_bounds hω0 hω_lt (hset j) (hlt j) (halt j)).2.2.1
  have hdiff_hi : ∀ j : ℕ,
      RatFunc.imagUniformError ω (r j) ≤
        RatFunc.imagUniformError ω (RatFunc.unitaryBestApproximant n ω) +
          2 * uniformityError n ω (r j) (η j) := fun j ↦ by
    have hbd := cor_errsandwich_bounds hω0 hω_lt (hset j) (hlt j) (halt j)
    have hpos := hbd.1
    have hrel := hbd.2.2.2
    rw [abs_of_nonneg (sub_nonneg.mpr hbd.2.2.1), div_le_iff₀ hpos] at hrel
    have hnn := (uniformityError_nonneg_le_one n ω (r j) (η j)).1
    have hmul : uniformityError n ω (r j) (η j) * RatFunc.imagUniformError ω (r j) ≤
        uniformityError n ω (r j) (η j) * 2 :=
      mul_le_mul_of_nonneg_left (hlt j).le hnn
    linarith
  have htend_hi : Filter.Tendsto (fun j ↦
      RatFunc.imagUniformError ω (RatFunc.unitaryBestApproximant n ω) +
        2 * uniformityError n ω (r j) (η j)) Filter.atTop
      (nhds (RatFunc.imagUniformError ω (RatFunc.unitaryBestApproximant n ω))) := by
    simpa using tendsto_const_nhds.add (hdelta.const_mul 2)
  have htend_err : Filter.Tendsto (fun j ↦ RatFunc.imagUniformError ω (r j)) Filter.atTop
      (nhds (RatFunc.imagUniformError ω (RatFunc.unitaryBestApproximant n ω))) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_hi hdiff_lo hdiff_hi
  exact prop_convergence hω0 hω_lt (fun j ↦ (hset j).mem_unitaryRatSet) htend_err

end Papers.arxiv_2504_10062
