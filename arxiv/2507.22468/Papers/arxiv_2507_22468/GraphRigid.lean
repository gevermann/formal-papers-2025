module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cheng Cheng, Baixiang Wu, Jun Xian, "Conjugate phase retrieval on graphs and with applications in
shift-invariant spaces", arXiv:2507.22468 (v1), https://arxiv.org/abs/2507.22468v1. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2507_22468/README.md. -/

public import TauCeti.Analysis.InnerProductSpace.Gram.Rigidity

/-!
# Conjugate Phase Equivalence, Non-Collinearity, and Complete-Graph Rigidity

This module formalizes the foundational complex-to-`ℝ²` equivalence, conjugate phase equivalence,
non-collinearity with the origin, and real/complex complete-graph rigidity from Section 2 and
Section 4 Proposition 4.1 of Cheng, Wu, and Xian
(`arXiv:2507.22468v1`).

## Main declarations

* `Papers.arxiv_2507_22468.toEuclidean2`: real-linear isometric equivalence `ℂ ≃ₗᵢ[ℝ] ℝ²`.
* `Papers.arxiv_2507_22468.ConjugatePhaseEquiv`: equivalence up to global unimodular phase
  and conjugation, and its characterization via `ℝ²` isometries.
* `Papers.arxiv_2507_22468.NonCollinear` and `Papers.arxiv_2507_22468.IsRealUpToPhase`:
  non-collinearity with the origin (`\eqref{noncollinear.def}`) and families real up to phase.
* `Papers.arxiv_2507_22468.exists_linearIsometryEquiv_of_norm_eq_and_sub_norm_eq` and
  `Papers.arxiv_2507_22468.exists_orthogonalGroup_of_norm_eq_and_sub_norm_eq`: real
  complete-graph rigidity in `ℝ^d`.
* `Papers.arxiv_2507_22468.conjugatePhaseEquiv_of_complete` and
  `Papers.arxiv_2507_22468.conjugatePhaseEquiv_fin_three`: complete-graph and `ℂ³` conjugate
  phase retrieval.

## Source correspondence

* Section 2, Proposition 2.1, and
  `\eqref{noncollinear.def}` in `arXiv:2507.22468v1`.
* Section 4, Proposition 4.1 in `arXiv:2507.22468v1`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_2507_22468

/-! ### Complex-to-`ℝ²` identification -/

/-- The canonical real-linear isometric equivalence identifying `ℂ` with `EuclideanSpace ℝ (Fin 2)`
via `z ↦ (z.re, z.im)`. -/
def toEuclidean2 : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun z := WithLp.toLp 2 ![z.re, z.im]
  map_add' z w := by ext i; fin_cases i <;> simp
  map_smul' r z := by ext i; fin_cases i <;> simp
  invFun v := ⟨v 0, v 1⟩
  left_inv z := by apply Complex.ext <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  norm_map' z := by
    rw [EuclideanSpace.norm_eq, Complex.norm_def]
    simp [Complex.normSq_apply, Fin.sum_univ_two, sq]

theorem toEuclidean2_def (z : ℂ) : toEuclidean2 z = WithLp.toLp 2 ![z.re, z.im] := by rfl

@[simp, grind =]
theorem toEuclidean2_apply_zero (z : ℂ) : toEuclidean2 z 0 = z.re := by rfl

@[simp, grind =]
theorem toEuclidean2_apply_one (z : ℂ) : toEuclidean2 z 1 = z.im := by rfl

@[simp, grind =]
theorem toEuclidean2_symm_apply (v : EuclideanSpace ℝ (Fin 2)) :
    toEuclidean2.symm v = ⟨v 0, v 1⟩ := by rfl

/-- The real inner product of `toEuclidean2 z` and `toEuclidean2 w` equals
`z.re * w.re + z.im * w.im`. -/
theorem inner_toEuclidean2 (z w : ℂ) :
    ⟪toEuclidean2 z, toEuclidean2 w⟫_ℝ = z.re * w.re + z.im * w.im := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

/-! ### Conjugate phase equivalence -/

/-- Two complex-valued families `f g : ι → ℂ` are conjugate-phase equivalent if `f` equals either
`e^{iα} g` or `e^{iα} conj(g)` for some real phase `α : ℝ`. -/
def ConjugatePhaseEquiv {ι : Type*} (f g : ι → ℂ) : Prop :=
  ∃ α : ℝ,
    (∀ i, f i = Complex.exp (Complex.I * (α : ℂ)) * g i) ∨
    (∀ i, f i = Complex.exp (Complex.I * (α : ℂ)) * star (g i))

theorem conjugatePhaseEquiv_def {ι : Type*} (f g : ι → ℂ) :
    ConjugatePhaseEquiv f g =
      (∃ α : ℝ,
        (∀ i, f i = Complex.exp (Complex.I * (α : ℂ)) * g i) ∨
        (∀ i, f i = Complex.exp (Complex.I * (α : ℂ)) * star (g i))) := by rfl

@[simp, grind =]
theorem conjugatePhaseEquiv_iff {ι : Type*} (f g : ι → ℂ) :
    ConjugatePhaseEquiv f g ↔
      ∃ α : ℝ,
        (∀ i, f i = Complex.exp (Complex.I * (α : ℂ)) * g i) ∨
        (∀ i, f i = Complex.exp (Complex.I * (α : ℂ)) * star (g i)) := by rfl

private theorem exists_exp_I_mul_of_norm_eq_one {c : ℂ} (hc : ‖c‖ = 1) :
    ∃ α : ℝ, Complex.exp (Complex.I * (α : ℂ)) = c := by
  refine ⟨c.arg, ?_⟩
  have h := Complex.norm_mul_exp_arg_mul_I c
  rw [hc, Complex.ofReal_one, one_mul, mul_comm] at h
  exact h

private theorem norm_exp_I_mul_ofReal (α : ℝ) :
    ‖Complex.exp (Complex.I * (α : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I α

private theorem mul_star_eq_one_of_norm_eq_one {c : ℂ} (hc : ‖c‖ = 1) :
    c * star c = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
  simp

/-- Characterization of `ConjugatePhaseEquiv` using a unimodular complex scalar `c`
(`‖c‖ = 1`). -/
theorem conjugatePhaseEquiv_iff_exists_norm_one {ι : Type*} (f g : ι → ℂ) :
    ConjugatePhaseEquiv f g ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ ((∀ i, f i = c * g i) ∨ (∀ i, f i = c * star (g i))) := by
  constructor
  · rintro ⟨α, h | h⟩
    · exact ⟨Complex.exp (Complex.I * (α : ℂ)), norm_exp_I_mul_ofReal α, Or.inl h⟩
    · exact ⟨Complex.exp (Complex.I * (α : ℂ)), norm_exp_I_mul_ofReal α, Or.inr h⟩
  · rintro ⟨c, hc, h | h⟩
    · obtain ⟨α, rfl⟩ := exists_exp_I_mul_of_norm_eq_one hc; exact ⟨α, Or.inl h⟩
    · obtain ⟨α, rfl⟩ := exists_exp_I_mul_of_norm_eq_one hc; exact ⟨α, Or.inr h⟩

/-- `ConjugatePhaseEquiv` is reflexive. -/
theorem ConjugatePhaseEquiv.refl {ι : Type*} (f : ι → ℂ) : ConjugatePhaseEquiv f f :=
  ⟨0, Or.inl fun i ↦ by simp⟩

/-- `ConjugatePhaseEquiv` is symmetric. -/
theorem ConjugatePhaseEquiv.symm {ι : Type*} {f g : ι → ℂ} (h : ConjugatePhaseEquiv f g) :
    ConjugatePhaseEquiv g f := by
  rw [conjugatePhaseEquiv_iff_exists_norm_one] at h ⊢
  obtain ⟨c, hc, hfg | hfg⟩ := h
  · refine ⟨star c, by simpa using hc, Or.inl fun i ↦ ?_⟩
    rw [hfg i, ← mul_assoc, mul_comm (star c) c, mul_star_eq_one_of_norm_eq_one hc, one_mul]
  · refine ⟨c, hc, Or.inr fun i ↦ ?_⟩
    rw [hfg i, star_mul, mul_comm (star (star (g i))), star_star, ← mul_assoc,
      mul_star_eq_one_of_norm_eq_one hc, one_mul]

/-- `ConjugatePhaseEquiv` is transitive. -/
theorem ConjugatePhaseEquiv.trans {ι : Type*} {f g h : ι → ℂ}
    (hfg : ConjugatePhaseEquiv f g) (hgh : ConjugatePhaseEquiv g h) :
    ConjugatePhaseEquiv f h := by
  rw [conjugatePhaseEquiv_iff_exists_norm_one] at hfg hgh ⊢
  obtain ⟨c₁, hc₁, h₁ | h₁⟩ := hfg <;> obtain ⟨c₂, hc₂, h₂ | h₂⟩ := hgh
  · exact ⟨c₁ * c₂, by simp [hc₁, hc₂], Or.inl fun i ↦ by rw [h₁ i, h₂ i, mul_assoc]⟩
  · exact ⟨c₁ * c₂, by simp [hc₁, hc₂], Or.inr fun i ↦ by rw [h₁ i, h₂ i, mul_assoc]⟩
  · exact ⟨c₁ * star c₂, by simp [hc₁, hc₂], Or.inr fun i ↦ by
      rw [h₁ i, h₂ i, star_mul, mul_comm (star (h i)), ← mul_assoc]⟩
  · exact ⟨c₁ * star c₂, by simp [hc₁, hc₂], Or.inl fun i ↦ by
      rw [h₁ i, h₂ i, star_mul, star_star, mul_comm (h i), ← mul_assoc]⟩

/-- Conjugate-phase equivalent families have equal pointwise norms. -/
theorem ConjugatePhaseEquiv.norm_eq {ι : Type*} {f g : ι → ℂ}
    (h : ConjugatePhaseEquiv f g) (i : ι) : ‖f i‖ = ‖g i‖ := by
  rw [conjugatePhaseEquiv_iff_exists_norm_one] at h
  obtain ⟨c, hc, hfg | hfg⟩ := h <;> simp [hfg i, hc]

/-- Conjugate-phase equivalent families have equal pairwise difference norms. -/
theorem ConjugatePhaseEquiv.sub_norm_eq {ι : Type*} {f g : ι → ℂ}
    (h : ConjugatePhaseEquiv f g) (i j : ι) : ‖f i - f j‖ = ‖g i - g j‖ := by
  rw [conjugatePhaseEquiv_iff_exists_norm_one] at h
  obtain ⟨c, hc, hfg | hfg⟩ := h
  · rw [hfg i, hfg j, ← mul_sub, norm_mul, hc, one_mul]
  · rw [hfg i, hfg j, ← mul_sub, ← star_sub, norm_mul, hc, one_mul, norm_star]

private def complexPhaseIsometry (c : ℂ) (hc : ‖c‖ = 1) (conj : Bool) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := if conj then c * star z else c * z
  map_add' z w := by cases conj <;> simp [mul_add]
  map_smul' r z := by cases conj <;> simp [Complex.real_smul] <;> ring
  invFun z := if conj then c * star z else star c * z
  left_inv z := by
    have hcc := mul_star_eq_one_of_norm_eq_one hc
    have hcc' : star c * c = 1 := by rw [mul_comm, hcc]
    cases conj
    · simp only [Bool.false_eq_true, ↓reduceIte, ← mul_assoc, hcc', one_mul]
    · simp only [↓reduceIte, star_mul, star_star, mul_comm z, ← mul_assoc, hcc, one_mul]
  right_inv z := by
    have hcc := mul_star_eq_one_of_norm_eq_one hc
    cases conj
    · simp only [Bool.false_eq_true, ↓reduceIte, ← mul_assoc, hcc, one_mul]
    · simp only [↓reduceIte, star_mul, star_star, mul_comm z, ← mul_assoc, hcc, one_mul]
  norm_map' z := by cases conj <;> simp [hc]

private theorem complex_linearIsometryEquiv_classification (T : ℂ ≃ₗᵢ[ℝ] ℂ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ((∀ z, T z = c * z) ∨ (∀ z, T z = c * star z)) := by
  let c : ℂ := T 1
  have hc : ‖c‖ = 1 := by simp [c]
  have hd : ‖T Complex.I‖ = 1 := by simp
  have hinner : c.re * (T Complex.I).re + c.im * (T Complex.I).im = 0 := by
    have h' : ⟪toEuclidean2 c, toEuclidean2 (T Complex.I)⟫_ℝ =
        ⟪toEuclidean2 1, toEuclidean2 Complex.I⟫_ℝ := by simp [c]
    rw [inner_toEuclidean2, inner_toEuclidean2] at h'
    simpa using h'
  have hc_sq : c.re ^ 2 + c.im ^ 2 = 1 := by
    have := congrArg (· ^ 2) hc
    rw [Complex.sq_norm, Complex.normSq_apply] at this
    simpa [sq] using this
  have hd_sq : (T Complex.I).re ^ 2 + (T Complex.I).im ^ 2 = 1 := by
    have := congrArg (· ^ 2) hd
    rw [Complex.sq_norm, Complex.normSq_apply] at this
    simpa [sq] using this
  have hsign := sq_eq_one_iff.mp (show (c.re * (T Complex.I).im - c.im * (T Complex.I).re) ^ 2 = 1
    by nlinarith [hinner, hc_sq, hd_sq])
  have hdecomp : ∀ z : ℂ, T z = (z.re : ℝ) • c + (z.im : ℝ) • T Complex.I := fun z ↦ by
    have hz : z = (z.re : ℝ) • (1 : ℂ) + (z.im : ℝ) • Complex.I := by
      apply Complex.ext <;> simp
    conv_lhs => rw [hz]
    rw [map_add, map_smul, map_smul]
  refine ⟨c, hc, ?_⟩
  rcases hsign with hpos | hneg
  · left
    have hTI : T Complex.I = c * Complex.I := by
      have hre : (T Complex.I).re = -c.im := by
        have h1 : (c.re ^ 2 + c.im ^ 2) * ((T Complex.I).re + c.im) = 0 := by
          calc
            (c.re ^ 2 + c.im ^ 2) * ((T Complex.I).re + c.im)
                = c.re * (c.re * (T Complex.I).re + c.im * (T Complex.I).im) -
                  c.im * (c.re * (T Complex.I).im - c.im * (T Complex.I).re - 1) +
                  c.im * (c.re ^ 2 + c.im ^ 2 - 1) := by ring
            _ = 0 := by rw [hinner, hpos, hc_sq]; ring
        rw [hc_sq, one_mul] at h1; linarith
      have him : (T Complex.I).im = c.re := by
        have h2 : (c.re ^ 2 + c.im ^ 2) * ((T Complex.I).im - c.re) = 0 := by
          calc
            (c.re ^ 2 + c.im ^ 2) * ((T Complex.I).im - c.re)
                = c.im * (c.re * (T Complex.I).re + c.im * (T Complex.I).im) +
                  c.re * (c.re * (T Complex.I).im - c.im * (T Complex.I).re - 1) -
                  c.re * (c.re ^ 2 + c.im ^ 2 - 1) := by ring
            _ = 0 := by rw [hinner, hpos, hc_sq]; ring
        rw [hc_sq, one_mul] at h2; linarith
      apply Complex.ext <;> simp [hre, him]
    intro z; rw [hdecomp z, hTI]; apply Complex.ext <;> simp <;> ring
  · right
    have hTI : T Complex.I = -(c * Complex.I) := by
      have hre : (T Complex.I).re = c.im := by
        have h1 : (c.re ^ 2 + c.im ^ 2) * ((T Complex.I).re - c.im) = 0 := by
          calc
            (c.re ^ 2 + c.im ^ 2) * ((T Complex.I).re - c.im)
                = c.re * (c.re * (T Complex.I).re + c.im * (T Complex.I).im) -
                  c.im * (c.re * (T Complex.I).im - c.im * (T Complex.I).re + 1) -
                  c.im * (c.re ^ 2 + c.im ^ 2 - 1) := by ring
            _ = 0 := by rw [hinner, hneg, hc_sq]; ring
        rw [hc_sq, one_mul] at h1; linarith
      have him : (T Complex.I).im = -c.re := by
        have h2 : (c.re ^ 2 + c.im ^ 2) * ((T Complex.I).im + c.re) = 0 := by
          calc
            (c.re ^ 2 + c.im ^ 2) * ((T Complex.I).im + c.re)
                = c.im * (c.re * (T Complex.I).re + c.im * (T Complex.I).im) +
                  c.re * (c.re * (T Complex.I).im - c.im * (T Complex.I).re + 1) +
                  c.re * (c.re ^ 2 + c.im ^ 2 - 1) := by ring
            _ = 0 := by rw [hinner, hneg, hc_sq]; ring
        rw [hc_sq, one_mul] at h2; linarith
      apply Complex.ext <;> simp [hre, him]
    intro z; rw [hdecomp z, hTI]; apply Complex.ext <;> simp <;> ring

/-- Conjugate phase equivalence of complex-valued families is equivalent to ambient real-linear
isometric equivalence of their `ℝ²` coordinate representations via `toEuclidean2`. -/
theorem conjugatePhaseEquiv_iff_exists_linearIsometryEquiv {ι : Type*} (f g : ι → ℂ) :
    ConjugatePhaseEquiv f g ↔
      ∃ e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
        ∀ i, e (toEuclidean2 (g i)) = toEuclidean2 (f i) := by
  rw [conjugatePhaseEquiv_iff_exists_norm_one]
  constructor
  · rintro ⟨c, hc, h | h⟩
    · exact ⟨toEuclidean2.symm.trans ((complexPhaseIsometry c hc false).trans toEuclidean2),
        fun i ↦ by simp [complexPhaseIsometry, h i]⟩
    · exact ⟨toEuclidean2.symm.trans ((complexPhaseIsometry c hc true).trans toEuclidean2),
        fun i ↦ by simp [complexPhaseIsometry, h i]⟩
  · rintro ⟨e, he⟩
    let T : ℂ ≃ₗᵢ[ℝ] ℂ := toEuclidean2.trans (e.trans toEuclidean2.symm)
    obtain ⟨c, hc, hT | hT⟩ := complex_linearIsometryEquiv_classification T
    · refine ⟨c, hc, Or.inl fun i ↦ ?_⟩
      have hTi : T (g i) = f i := by simp [T, he i]
      rw [← hTi, hT]
    · refine ⟨c, hc, Or.inr fun i ↦ ?_⟩
      have hTi : T (g i) = f i := by simp [T, he i]
      rw [← hTi, hT]

/-! ### Non-collinearity and real-up-to-phase signals -/

/-- Two complex numbers `z` and `w` are non-collinear with the origin if `z * star w ≠ w * star z`,
equivalently they do not lie on a common real line through the origin in `ℂ`. -/
def NonCollinear (z w : ℂ) : Prop :=
  z * star w ≠ w * star z

theorem nonCollinear_def (z w : ℂ) : NonCollinear z w = (z * star w ≠ w * star z) := by rfl

@[simp, grind =]
theorem nonCollinear_iff (z w : ℂ) : NonCollinear z w ↔ z * star w ≠ w * star z := by rfl

/-- Non-collinearity in terms of the 2D determinant `z.re * w.im - w.re * z.im`. -/
theorem nonCollinear_iff_re_mul_im_ne (z w : ℂ) :
    NonCollinear z w ↔ z.re * w.im ≠ w.re * z.im := by
  rw [nonCollinear_iff, ne_eq, Complex.ext_iff]
  simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  constructor
  · intro h hdet; apply h; constructor <;> linarith
  · intro hdet ⟨_, him⟩; apply hdet; linarith

/-- If `NonCollinear z w`, then `z ≠ 0`. -/
theorem NonCollinear.ne_zero_left {z w : ℂ} (h : NonCollinear z w) : z ≠ 0 := by
  rintro rfl; exact h (by simp)

/-- If `NonCollinear z w`, then `w ≠ 0`. -/
theorem NonCollinear.ne_zero_right {z w : ℂ} (h : NonCollinear z w) : w ≠ 0 := by
  rintro rfl; exact h (by simp)

/-- Non-collinearity is irreflexive, so `NonCollinear (f i) (f j)` forces `i ≠ j`. -/
theorem NonCollinear.ne_of_apply {ι : Type*} {f : ι → ℂ} {i j : ι}
    (h : NonCollinear (f i) (f j)) : i ≠ j := by
  rintro rfl; exact h rfl

/-- Non-collinearity is symmetric. -/
theorem NonCollinear.symm {z w : ℂ} (h : NonCollinear z w) : NonCollinear w z :=
  fun heq ↦ h heq.symm

/-- Non-collinearity is invariant under multiplication by a unimodular phase factor `e^{iα}`. -/
theorem NonCollinear.smul_exp {z w : ℂ} (h : NonCollinear z w) (α : ℝ) :
    NonCollinear (Complex.exp (Complex.I * (α : ℂ)) * z)
      (Complex.exp (Complex.I * (α : ℂ)) * w) := by
  intro heq
  apply h
  have hcc := mul_star_eq_one_of_norm_eq_one (norm_exp_I_mul_ofReal α)
  have hmul : ∀ a b : ℂ, Complex.exp (Complex.I * (α : ℂ)) * a *
      star (Complex.exp (Complex.I * (α : ℂ)) * b) = a * star b := fun a b ↦ by
    rw [star_mul]
    calc
      Complex.exp (Complex.I * (α : ℂ)) * a *
          (star b * star (Complex.exp (Complex.I * (α : ℂ))))
          = (Complex.exp (Complex.I * (α : ℂ)) * star (Complex.exp (Complex.I * (α : ℂ)))) *
              (a * star b) := by ring
      _ = a * star b := by rw [hcc, one_mul]
  rw [← hmul z w, ← hmul w z]
  exact heq

/-- Non-collinearity is invariant under complex conjugation. -/
theorem NonCollinear.conj {z w : ℂ} (h : NonCollinear z w) : NonCollinear (star z) (star w) := by
  intro heq
  apply h
  have := congrArg star heq
  simpa [star_mul, mul_comm] using this

/-- A complex-valued family `f : ι → ℂ` is real up to a global phase if `f i = e^{iα} r i` for
some real phase `α : ℝ` and real-valued family `r : ι → ℝ`. -/
def IsRealUpToPhase {ι : Type*} (f : ι → ℂ) : Prop :=
  ∃ (α : ℝ) (r : ι → ℝ), ∀ i, f i = Complex.exp (Complex.I * (α : ℂ)) * (r i : ℂ)

theorem isRealUpToPhase_def {ι : Type*} (f : ι → ℂ) :
    IsRealUpToPhase f =
      (∃ (α : ℝ) (r : ι → ℝ), ∀ i, f i = Complex.exp (Complex.I * (α : ℂ)) * (r i : ℂ)) := by rfl

@[simp, grind =]
theorem isRealUpToPhase_iff {ι : Type*} (f : ι → ℂ) :
    IsRealUpToPhase f ↔
      ∃ (α : ℝ) (r : ι → ℝ), ∀ i, f i = Complex.exp (Complex.I * (α : ℂ)) * (r i : ℂ) := by rfl

/-- A complex-valued family fails to be real up to a global phase if and only if it admits a
non-collinear pair of values. -/
theorem exists_nonCollinear_of_not_realUpToPhase {ι : Type*} (f : ι → ℂ) :
    ¬ IsRealUpToPhase f ↔ ∃ i j, NonCollinear (f i) (f j) := by
  constructor
  · intro hnot
    by_contra hcol
    push Not at hcol
    apply hnot
    by_cases hzero : ∀ i, f i = 0
    · exact ⟨0, fun _ ↦ 0, fun i ↦ by simp [hzero i]⟩
    · push Not at hzero
      obtain ⟨i₀, hi₀⟩ := hzero
      have hnorm : ‖f i₀‖ ≠ 0 := norm_ne_zero_iff.mpr hi₀
      let c : ℂ := f i₀ / (‖f i₀‖ : ℂ)
      have hc : ‖c‖ = 1 := by simp [c, hnorm]
      obtain ⟨α, hα⟩ := exists_exp_I_mul_of_norm_eq_one hc
      have hcc := mul_star_eq_one_of_norm_eq_one (norm_exp_I_mul_ofReal α)
      refine ⟨α, fun j ↦ (f j * star (Complex.exp (Complex.I * (α : ℂ)))).re, fun j ↦ ?_⟩
      have hcolj : f j * star (f i₀) = f i₀ * star (f j) := by
        have := hcol j i₀
        rwa [nonCollinear_iff, not_not] at this
      have him : (f j * star (Complex.exp (Complex.I * (α : ℂ)))).im = 0 := by
        have hstar : star (Complex.exp (Complex.I * (α : ℂ))) =
            star (f i₀) / (‖f i₀‖ : ℂ) := by rw [hα]; simp [c]
        rw [hstar, ← mul_div_assoc]
        have hreal : star (f j * star (f i₀)) = f j * star (f i₀) := by
          rw [star_mul, star_star, hcolj, mul_comm]
        have him0 : (f j * star (f i₀)).im = 0 := by
          have hreim := congrArg Complex.im hreal
          rw [Complex.star_def, Complex.conj_im] at hreim
          rw [Complex.star_def]
          linarith
        rw [Complex.div_ofReal_im, him0, zero_div]
      have hcast : ((f j * star (Complex.exp (Complex.I * (α : ℂ)))).re : ℂ) =
          f j * star (Complex.exp (Complex.I * (α : ℂ))) := by
        apply Complex.ext
        · exact Complex.ofReal_re _
        · rw [Complex.ofReal_im, him]
      rw [hcast]
      calc
        f j = 1 * f j := (one_mul _).symm
        _ = (Complex.exp (Complex.I * (α : ℂ)) * star (Complex.exp (Complex.I * (α : ℂ)))) *
              f j := by rw [hcc]
        _ = Complex.exp (Complex.I * (α : ℂ)) *
              (f j * star (Complex.exp (Complex.I * (α : ℂ)))) := by ring
  · rintro ⟨i, j, hij⟩ ⟨α, r, hr⟩
    apply hij
    rw [hr i, hr j, star_mul, star_mul]
    simp only [Complex.star_def, Complex.conj_ofReal]
    ring

/-! ### Complete-graph rigidity in `ℝ^d` and `ℂ` -/

private theorem real_inner_eq_of_norm_eq_and_sub_norm_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u v u' v' : E} (hu : ‖u‖ = ‖u'‖) (hv : ‖v‖ = ‖v'‖)
    (huv : ‖u - v‖ = ‖u' - v'‖) : ⟪u, v⟫_ℝ = ⟪u', v'⟫_ℝ := by
  have h1 : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2 := norm_sub_sq_real u v
  have h2 : ‖u' - v'‖ ^ 2 = ‖u'‖ ^ 2 - 2 * ⟪u', v'⟫_ℝ + ‖v'‖ ^ 2 := norm_sub_sq_real u' v'
  rw [hu, hv, huv] at h1
  linarith

/-- Real complete-graph rigidity: two `ℝ^d`-valued signals with identical vertex norms and
distinct-pair difference norms differ by a linear isometric equivalence of `ℝ^d`. -/
theorem exists_linearIsometryEquiv_of_norm_eq_and_sub_norm_eq {V : Type*} {d : ℕ}
    {f g : V → EuclideanSpace ℝ (Fin d)}
    (hnorm : ∀ n, ‖f n‖ = ‖g n‖)
    (hdiff : ∀ {n m : V}, n ≠ m → ‖f n - f m‖ = ‖g n - g m‖) :
    ∃ e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d), ∀ n, e (g n) = f n := by
  refine TauCeti.exists_linearIsometryEquiv_of_inner_eq (v := g) (w := f) fun n m ↦ ?_
  by_cases hnm : n = m
  · subst hnm
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hnorm n]
  · exact (real_inner_eq_of_norm_eq_and_sub_norm_eq (hnorm n) (hnorm m) (hdiff hnm)).symm

/-- Real complete-graph rigidity in explicit orthogonal-matrix form: two `ℝ^d`-valued signals with
identical vertex norms and distinct-pair difference norms differ by multiplication by a `d × d`
orthogonal matrix. -/
theorem exists_orthogonalGroup_of_norm_eq_and_sub_norm_eq {V : Type*} {d : ℕ}
    {f g : V → EuclideanSpace ℝ (Fin d)}
    (hnorm : ∀ n, ‖f n‖ = ‖g n‖)
    (hdiff : ∀ {n m : V}, n ≠ m → ‖f n - f m‖ = ‖g n - g m‖) :
    ∃ O : Matrix.orthogonalGroup (Fin d) ℝ, ∀ n, O.1.mulVec (g n) = f n := by
  obtain ⟨e, he⟩ := exists_linearIsometryEquiv_of_norm_eq_and_sub_norm_eq hnorm hdiff
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let O : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix b.toBasis b.toBasis e.toLinearMap
  refine ⟨⟨O, e.toMatrix_mem_unitaryGroup b b⟩, fun n ↦ ?_⟩
  have hmul : O.mulVec (b.toBasis.repr (g n)) = b.toBasis.repr (e (g n)) :=
    LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis e.toLinearMap (g n)
  have hrepr : ∀ x : EuclideanSpace ℝ (Fin d), (⇑(b.toBasis.repr x) : Fin d → ℝ) = x.ofLp :=
    fun x ↦ funext fun i ↦ rfl
  ext i
  have hi := congrFun hmul i
  rw [he n, hrepr (g n), hrepr (f n)] at hi
  exact hi

/-- Complete-graph conjugate phase retrieval: any complex-valued signal on an arbitrary vertex set
is determined up to global phase and conjugation by its vertex norms and distinct-pair difference
norms. -/
theorem conjugatePhaseEquiv_of_complete {V : Type*} {f g : V → ℂ}
    (hnorm : ∀ n, ‖f n‖ = ‖g n‖)
    (hdiff : ∀ {n m : V}, n ≠ m → ‖f n - f m‖ = ‖g n - g m‖) :
    ConjugatePhaseEquiv f g := by
  rw [conjugatePhaseEquiv_iff_exists_linearIsometryEquiv]
  refine exists_linearIsometryEquiv_of_norm_eq_and_sub_norm_eq
    (f := fun n ↦ toEuclidean2 (f n)) (g := fun n ↦ toEuclidean2 (g n)) ?_ ?_
  · intro n; simpa only [LinearIsometryEquiv.norm_map] using hnorm n
  · intro n m hnm; simpa only [← map_sub, LinearIsometryEquiv.norm_map] using hdiff hnm

/-- Three-vertex conjugate phase retrieval: a vector `x : Fin 3 → ℂ` is determined up to a global
unimodular constant and conjugation by its absolute magnitudes `‖x n‖` and relative magnitudes
`‖x n - x m‖`. -/
theorem conjugatePhaseEquiv_fin_three {x y : Fin 3 → ℂ}
    (hnorm : ∀ n, ‖x n‖ = ‖y n‖)
    (hdiff : ∀ n m, ‖x n - x m‖ = ‖y n - y m‖) :
    ConjugatePhaseEquiv x y :=
  conjugatePhaseEquiv_of_complete hnorm fun {_ _} _ ↦ hdiff _ _

end Papers.arxiv_2507_22468

end
