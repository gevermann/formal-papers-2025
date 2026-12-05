module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Kiefer, Björn Schäfer, "Complete
   Classification of Directed Quantum Graphs on M2", arXiv:2507.15534 (v2),
   https://arxiv.org/abs/2507.15534v2, DOI: https://doi.org/10.1007/s11005-026-02052-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Papers.arxiv_2507_15534.MoebiusLines

import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Classification of Lines and Stabilizers in $\mathbb{C}^2$ and $\mathbb{C}^3$

Classification of one-dimensional subspaces and canonical spanning vectors $(1, i\beta)^t \in
\mathbb{C}^2$ and $(1, i\beta, 0)^t \in \mathbb{C}^3$ up to $\mathrm{SO}(2)$, $\mathrm{O}(2)$,
and $\mathrm{SO}(3)$ transformations, stabilizer characterizations, and half-plane / positive-real
phase normalizations under standard Lean axioms (`arXiv:2507.15534v2`, Sections 4.1–4.2).

## Main declarations
* `Papers.arxiv_2507_15534.c2CanonVec`, `Papers.arxiv_2507_15534.c3CanonVec`: canonical line
  representatives.
* `Papers.arxiv_2507_15534.existsUnique_so2_mem_span_c2CanonVec`,
  `Papers.arxiv_2507_15534.existsUnique_o2_mem_span_c2CanonVec`: unique orbit parameters
  $\beta \in [-1, 1]$ under $\mathrm{SO}(2)$ and $\beta \in [0, 1]$ under $\mathrm{O}(2)$.
* `Papers.arxiv_2507_15534.exists_so3_smul_eq_c3CanonVec`,
  `Papers.arxiv_2507_15534.exists_so2_smul_eq_c2CanonVec`: existence of real rotations carrying
  nonzero vectors to canonical form.
* `Papers.arxiv_2507_15534.smul_so3_c3CanonVec_eq_iff`,
  `Papers.arxiv_2507_15534.smul_so2_c2CanonVec_eq_iff`: stabilizer characterizations.
* `Papers.arxiv_2507_15534.InArgHalfPlane`, `Papers.arxiv_2507_15534.IsNonnegRealComplex`,
  `Papers.arxiv_2507_15534.IsPosRealComplex`: canonical complex phase and sign normalizations.

## Source correspondence
* `\label{lin::lemma:lines_in_C2_via_Möbius_trafo}`
  (`Chapter/4_classification_of_lines.tex`):
  `existsUnique_so2_mem_span_c2CanonVec`, `existsUnique_o2_mem_span_c2CanonVec`.
* `\label{lin::lemma:existence_of_index_beta_for_lines_in_C3}`:
  `exists_so3_smul_eq_c3CanonVec`, `exists_so2_smul_eq_c2CanonVec`.
* `\label{lin::lemma:uniqueness_of_index_beta_for_lines_in_C3}`: `smul_so3_c3CanonVec_eq_iff`.
* `\label{lin::lemma:uniqueness_of_lambda_in_C2}`: `smul_so2_c2CanonVec_eq_iff`.

## Formalization Notes
None.
-/

public section

noncomputable section

open scoped InnerProductSpace OnePoint ComplexConjugate

namespace Papers.arxiv_2507_15534

/-! ### 3. Canonical Vectors and Classification of Lines in `ℂ²` and `ℂ³` -/

section CanonicalLines

/-- Canonical vector $(1, i\beta)^t \in \mathbb{C}^2$ representing lines in $\mathbb{C}^2$ up to
orthogonal rotations. -/
def c2CanonVec (β : ℝ) : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, Complex.I * β]

/-- Definitional formula for `c2CanonVec`. -/
theorem c2CanonVec_def (β : ℝ) : c2CanonVec β = WithLp.toLp 2 ![1, Complex.I * β] := by rfl

/-- Coordinate `0` of `c2CanonVec β`. -/
@[simp, grind =] theorem c2CanonVec_zero (β : ℝ) : c2CanonVec β 0 = 1 := by rfl

/-- Coordinate `1` of `c2CanonVec β`. -/
@[simp, grind =] theorem c2CanonVec_one (β : ℝ) : c2CanonVec β 1 = Complex.I * β := by rfl

/-- `c2CanonVec β` is nonzero for every $\beta \in \mathbb{R}$. -/
@[simp]
theorem c2CanonVec_ne_zero (β : ℝ) : c2CanonVec β ≠ 0 := fun h ↦ by
  simpa using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h

/-- Canonical vector $(1, i\beta, 0)^t \in \mathbb{C}^3$ representing lines in $\mathbb{C}^3$ up to
$\mathrm{SO}(3)$ rotations. -/
def c3CanonVec (β : ℝ) : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 ![1, Complex.I * β, 0]

/-- Definitional formula for `c3CanonVec`. -/
theorem c3CanonVec_def (β : ℝ) : c3CanonVec β = WithLp.toLp 2 ![1, Complex.I * β, 0] := by rfl

/-- Coordinate `0` of `c3CanonVec β`. -/
@[simp, grind =] theorem c3CanonVec_zero (β : ℝ) : c3CanonVec β 0 = 1 := by rfl

/-- Coordinate `1` of `c3CanonVec β`. -/
@[simp, grind =] theorem c3CanonVec_one (β : ℝ) : c3CanonVec β 1 = Complex.I * β := by rfl

/-- Coordinate `2` of `c3CanonVec β`. -/
@[simp, grind =] theorem c3CanonVec_two (β : ℝ) : c3CanonVec β 2 = 0 := by rfl

/-- `c3CanonVec β` is nonzero for every $\beta \in \mathbb{R}$. -/
@[simp]
theorem c3CanonVec_ne_zero (β : ℝ) : c3CanonVec β ≠ 0 := fun h ↦ by
  simpa using congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 0) h

/-! #### Cayley diagonalization helper for `SO(2)` and `O(2)` on `ℂ²` -/

private def cayleyMinus (u : EuclideanSpace ℂ (Fin 2)) : ℂ := u 0 - Complex.I * u 1

private def cayleyPlus (u : EuclideanSpace ℂ (Fin 2)) : ℂ := u 0 + Complex.I * u 1

private lemma cayleyMinus_smul (c : ℂ) (u : EuclideanSpace ℂ (Fin 2)) :
    cayleyMinus (c • u) = c * cayleyMinus u := by
  simp only [cayleyMinus, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma cayleyPlus_smul (c : ℂ) (u : EuclideanSpace ℂ (Fin 2)) :
    cayleyPlus (c • u) = c * cayleyPlus u := by
  simp only [cayleyPlus, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma cayley_eq_iff (u v : EuclideanSpace ℂ (Fin 2)) :
    u = v ↔ cayleyMinus u = cayleyMinus v ∧ cayleyPlus u = cayleyPlus v := by
  refine ⟨fun h ↦ by subst h; exact ⟨rfl, rfl⟩, fun ⟨hm, hp⟩ ↦ ?_⟩
  dsimp only [cayleyMinus, cayleyPlus] at hm hp
  have h0 : u 0 = v 0 := by linear_combination (hm + hp) / 2
  have h1 : u 1 = v 1 := by
    have hI : (2 * Complex.I) * (u 1 - v 1) = 0 := by linear_combination hp - hm
    have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    exact sub_eq_zero.mp ((mul_eq_zero.mp hI).resolve_left h2I)
  ext i
  fin_cases i <;> assumption

private lemma cayley_ne_zero_of_ne_zero {u : EuclideanSpace ℂ (Fin 2)} (hu : u ≠ 0) :
    0 < ‖cayleyMinus u‖ + ‖cayleyPlus u‖ := by
  by_contra hle
  have hm0 : cayleyMinus u = 0 :=
    norm_eq_zero.mp (le_antisymm (by linarith [norm_nonneg (cayleyPlus u)]) (norm_nonneg _))
  have hp0 : cayleyPlus u = 0 :=
    norm_eq_zero.mp (le_antisymm (by linarith [norm_nonneg (cayleyMinus u)]) (norm_nonneg _))
  exact hu ((cayley_eq_iff u 0).mpr ⟨by simpa [cayleyMinus] using hm0,
    by simpa [cayleyPlus] using hp0⟩)

private lemma cayleyMinus_c2CanonVec (β : ℝ) : cayleyMinus (c2CanonVec β) = 1 + β := by
  apply Complex.ext <;> simp [cayleyMinus]

private lemma cayleyPlus_c2CanonVec (β : ℝ) : cayleyPlus (c2CanonVec β) = 1 - β := by
  (apply Complex.ext <;> simp [cayleyPlus]); ring

private lemma cayleyMinus_so2 (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ)
    (u : EuclideanSpace ℂ (Fin 2)) :
    cayleyMinus (soActLinearIsometryEquiv R u) =
      ((R.1 0 0 : ℂ) + Complex.I * (R.1 0 1 : ℂ)) * cayleyMinus u := by
  obtain ⟨h00, h01, _⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp R.2
  have h10 : R.1 1 0 = -R.1 0 1 := by linarith
  rw [cayleyMinus, soActLinearIsometryEquiv_apply_coord, soActLinearIsometryEquiv_apply_coord,
    Fin.sum_univ_two, Fin.sum_univ_two, ← h00, h10, cayleyMinus]
  apply Complex.ext <;> simp <;> ring

private lemma cayleyPlus_so2 (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ)
    (u : EuclideanSpace ℂ (Fin 2)) :
    cayleyPlus (soActLinearIsometryEquiv R u) =
      ((R.1 0 0 : ℂ) - Complex.I * (R.1 0 1 : ℂ)) * cayleyPlus u := by
  obtain ⟨h00, h01, _⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp R.2
  have h10 : R.1 1 0 = -R.1 0 1 := by linarith
  rw [cayleyPlus, soActLinearIsometryEquiv_apply_coord, soActLinearIsometryEquiv_apply_coord,
    Fin.sum_univ_two, Fin.sum_univ_two, ← h00, h10, cayleyPlus]
  apply Complex.ext <;> simp <;> ring

private lemma norm_so2_unit_add (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    ‖(R.1 0 0 : ℂ) + Complex.I * (R.1 0 1 : ℂ)‖ = 1 := by
  obtain ⟨_, _, hsq⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp R.2
  rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply]
  simpa [sq] using hsq

private lemma norm_so2_unit_sub (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    ‖(R.1 0 0 : ℂ) - Complex.I * (R.1 0 1 : ℂ)‖ = 1 := by
  obtain ⟨_, _, hsq⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp R.2
  rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply]
  simpa [sq] using hsq

private lemma norm_one_add_ofReal {β : ℝ} (h : -1 ≤ β) : ‖(1 : ℂ) + β‖ = 1 + β := by
  rw [show (1 : ℂ) + β = ((1 + β : ℝ) : ℂ) by push_cast; ring]
  exact Complex.norm_of_nonneg (by linarith)

private lemma norm_one_sub_ofReal {β : ℝ} (h : β ≤ 1) : ‖(1 : ℂ) - β‖ = 1 - β := by
  rw [show (1 : ℂ) - β = ((1 - β : ℝ) : ℂ) by push_cast; ring]
  exact Complex.norm_of_nonneg (by linarith)

private def unitPhase (z : ℂ) : ℂ := if z = 0 then 1 else z / ‖z‖

private lemma norm_unitPhase (z : ℂ) : ‖unitPhase z‖ = 1 := by
  unfold unitPhase; split_ifs with hz
  · simp
  · rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hz)]

private lemma unitPhase_mul_norm (z : ℂ) : unitPhase z * (‖z‖ : ℂ) = z := by
  unfold unitPhase; split_ifs with hz
  · simp [hz]
  · exact div_mul_cancel₀ z (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))

private def so2OfUnitComplex (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
  ⟨Matrix.of ![![ζ.re, ζ.im], ![-ζ.im, ζ.re]], by
    rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff]
    have hn : Complex.normSq ζ = 1 := by rw [Complex.normSq_eq_norm_sq, hζ, one_pow]
    exact ⟨rfl, by simp, by simpa [Complex.normSq_apply, sq] using hn⟩⟩

/-- **Classification of lines in $\mathbb{C}^2$ up to $\mathrm{SO}(2)$**: for every nonzero vector
$v \in \mathbb{C}^2$, there exists a unique $\beta \in [-1, 1]$ such that $R v \in \mathrm{span}
\{c2CanonVec\;\beta\}$ for some $R \in \mathrm{SO}(2)$. -/
theorem existsUnique_so2_mem_span_c2CanonVec {v : EuclideanSpace ℂ (Fin 2)} (hv : v ≠ 0) :
    ∃! β : ℝ, β ∈ Set.Icc (-1 : ℝ) 1 ∧
      ∃ R : Matrix.specialOrthogonalGroup (Fin 2) ℝ,
        soActLinearIsometryEquiv R v ∈ Submodule.span ℂ {c2CanonVec β} := by
  let m := cayleyMinus v; let p := cayleyPlus v
  have hpos : 0 < ‖m‖ + ‖p‖ := cayley_ne_zero_of_ne_zero hv
  let β₀ : ℝ := (‖m‖ - ‖p‖) / (‖m‖ + ‖p‖)
  have hβ₀_mem : β₀ ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [Set.mem_Icc, le_div_iff₀ hpos, div_le_iff₀ hpos]
    exact ⟨by linarith [norm_nonneg m, norm_nonneg p],
      by linarith [norm_nonneg m, norm_nonneg p]⟩
  refine ⟨β₀, ⟨hβ₀_mem, ?_⟩, fun β ⟨hβ_mem, R, hR⟩ ↦ ?_⟩
  · let u_m := unitPhase m; let u_p := unitPhase p
    have hum : ‖u_m‖ = 1 := norm_unitPhase m
    have hup : ‖u_p‖ = 1 := norm_unitPhase p
    let q : ℂ := u_p / u_m
    let ζ : ℂ := Complex.exp ((q.arg / 2 : ℝ) * Complex.I)
    have hζ : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hζ_sq : ζ * ζ = q := by
      have hq : ‖q‖ = 1 := by rw [norm_div, hum, hup, div_one]
      calc ζ * ζ = Complex.exp ((q.arg : ℂ) * Complex.I) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
        _ = ‖q‖ * Complex.exp ((q.arg : ℂ) * Complex.I) := by rw [hq, Complex.ofReal_one, one_mul]
        _ = q := Complex.norm_mul_exp_arg_mul_I q
    have hζ_conj : conj ζ * ζ = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ, one_pow, Complex.ofReal_one]
    let R := so2OfUnitComplex ζ hζ
    let s : ℝ := (‖m‖ + ‖p‖) / 2
    let c : ℂ := (ζ * u_m) * (s : ℂ)
    refine ⟨R, Submodule.mem_span_singleton.mpr ⟨c, ?_⟩⟩
    rw [eq_comm, cayley_eq_iff]
    have hR0 : (R.1 0 0 : ℂ) + Complex.I * (R.1 0 1 : ℂ) = ζ := by
      simp only [R, so2OfUnitComplex, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [mul_comm Complex.I, Complex.re_add_im]
    have hR1 : (R.1 0 0 : ℂ) - Complex.I * (R.1 0 1 : ℂ) = conj ζ := by
      simp only [R, so2OfUnitComplex, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      apply Complex.ext <;> simp
    have h1add : s * (1 + β₀) = ‖m‖ := by dsimp only [s, β₀]; field_simp [hpos.ne']; ring
    have h1sub : s * (1 - β₀) = ‖p‖ := by dsimp only [s, β₀]; field_simp [hpos.ne']; ring
    constructor
    · rw [cayleyMinus_so2, hR0, cayleyMinus_smul, cayleyMinus_c2CanonVec]
      have hm_ph : cayleyMinus v = u_m * (‖m‖ : ℂ) := (unitPhase_mul_norm m).symm
      have hs1 : (‖m‖ : ℂ) = (s : ℂ) * (1 + (β₀ : ℂ)) := by exact_mod_cast h1add.symm
      rw [hm_ph, hs1]; dsimp only [c]; ring
    · rw [cayleyPlus_so2, hR1, cayleyPlus_smul, cayleyPlus_c2CanonVec]
      have hconj_up : conj ζ * u_p = ζ * u_m := by
        have hum_ne : u_m ≠ 0 := norm_ne_zero_iff.mp (by rw [hum]; exact one_ne_zero)
        have hup_eq : u_p = (ζ * ζ) * u_m := by rw [hζ_sq]; exact (div_mul_cancel₀ u_p hum_ne).symm
        rw [hup_eq, ← mul_assoc, ← mul_assoc, hζ_conj, one_mul]
      have hp_ph : cayleyPlus v = u_p * (‖p‖ : ℂ) := (unitPhase_mul_norm p).symm
      have hs2 : (‖p‖ : ℂ) = (s : ℂ) * (1 - (β₀ : ℂ)) := by exact_mod_cast h1sub.symm
      calc conj ζ * cayleyPlus v = conj ζ * (u_p * (‖p‖ : ℂ)) := congrArg (conj ζ * ·) hp_ph
        _ = (conj ζ * u_p) * (‖p‖ : ℂ) := (mul_assoc _ _ _).symm
        _ = (ζ * u_m) * ((s : ℂ) * (1 - (β₀ : ℂ))) := by rw [hconj_up, hs2]
        _ = c * (1 - (β₀ : ℂ)) := by dsimp only [c]; ring
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hR
    have hm_eq : ((R.1 0 0 : ℂ) + Complex.I * (R.1 0 1 : ℂ)) * m = c * (1 + β) := by
      rw [← cayleyMinus_so2 R v, ← hc, cayleyMinus_smul, cayleyMinus_c2CanonVec]
    have hp_eq : ((R.1 0 0 : ℂ) - Complex.I * (R.1 0 1 : ℂ)) * p = c * (1 - β) := by
      rw [← cayleyPlus_so2 R v, ← hc, cayleyPlus_smul, cayleyPlus_c2CanonVec]
    have hm_norm : ‖m‖ = ‖c‖ * (1 + β) := by
      have hn := congrArg norm hm_eq
      rwa [norm_mul, norm_so2_unit_add, one_mul, norm_mul, norm_one_add_ofReal hβ_mem.1] at hn
    have hp_norm : ‖p‖ = ‖c‖ * (1 - β) := by
      have hn := congrArg norm hp_eq
      rwa [norm_mul, norm_so2_unit_sub, one_mul, norm_mul, norm_one_sub_ofReal hβ_mem.2] at hn
    have hsum : ‖m‖ + ‖p‖ = 2 * ‖c‖ := by linarith
    have hdiff : ‖m‖ - ‖p‖ = (‖m‖ + ‖p‖) * β := by
      calc ‖m‖ - ‖p‖ = (2 * ‖c‖) * β := by rw [hm_norm, hp_norm]; ring
        _ = (‖m‖ + ‖p‖) * β := by rw [hsum]
    dsimp only [β₀]; rw [hdiff, mul_div_cancel_left₀ _ hpos.ne']

private def o2ReflectSnd : Matrix.orthogonalGroup (Fin 2) ℝ :=
  TauCeti.orthogonalDiagonalReflection ℝ 1

private lemma det_o2ReflectSnd : o2ReflectSnd.1.det = -1 :=
  TauCeti.det_orthogonalDiagonalReflection ℝ 1

private lemma orthAct_o2ReflectSnd_c2CanonVec (β : ℝ) :
    orthActLinearIsometryEquiv o2ReflectSnd (c2CanonVec β) = c2CanonVec (-β) := by
  ext i
  rw [orthActLinearIsometryEquiv_apply_coord, Fin.sum_univ_two]
  fin_cases i <;> simp [o2ReflectSnd]

/-- **Classification of lines in $\mathbb{C}^2$ up to $\mathrm{O}(2)$**: for every nonzero vector
$v \in \mathbb{C}^2$, there exists a unique $\beta \in [0, 1]$ such that $Q v \in \mathrm{span}
\{c2CanonVec\;\beta\}$ for some $Q \in \mathrm{O}(2)$. -/
theorem existsUnique_o2_mem_span_c2CanonVec {v : EuclideanSpace ℂ (Fin 2)} (hv : v ≠ 0) :
    ∃! β : ℝ, β ∈ Set.Icc (0 : ℝ) 1 ∧
      ∃ Q : Matrix.orthogonalGroup (Fin 2) ℝ,
        orthActLinearIsometryEquiv Q v ∈ Submodule.span ℂ {c2CanonVec β} := by
  obtain ⟨β₀, ⟨hβ₀_mem, R₀, hR₀⟩, hβ₀_uniq⟩ := existsUnique_so2_mem_span_c2CanonVec hv
  have hlift : ∀ (β : ℝ) (Q : Matrix.orthogonalGroup (Fin 2) ℝ),
      orthActLinearIsometryEquiv Q v ∈ Submodule.span ℂ {c2CanonVec β} →
      ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
        ∃ R : Matrix.specialOrthogonalGroup (Fin 2) ℝ,
          soActLinearIsometryEquiv R v ∈ Submodule.span ℂ {c2CanonVec (ε * β)} := by
    intro β Q hQ
    rcases TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup Q.2 with hdet | hdet
    · refine ⟨1, Or.inl rfl, ⟨Q.1, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨Q.2, hdet⟩⟩, ?_⟩
      simpa [soActLinearIsometryEquiv_def] using hQ
    · let R : Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
        ⟨(o2ReflectSnd * Q).1, Matrix.mem_specialOrthogonalGroup_iff.mpr
          ⟨(o2ReflectSnd * Q).2, by
            rw [Submonoid.coe_mul, Matrix.det_mul, det_o2ReflectSnd, hdet]; ring⟩⟩
      refine ⟨-1, Or.inr rfl, R, ?_⟩
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hQ
      refine Submodule.mem_span_singleton.mpr ⟨c, ?_⟩
      have hact : soActLinearIsometryEquiv R v =
          orthActLinearIsometryEquiv o2ReflectSnd (orthActLinearIsometryEquiv Q v) := by
        rw [soActLinearIsometryEquiv_def]
        change orthActLinearIsometryEquiv (o2ReflectSnd * Q) v = _
        rw [orthActLinearIsometryEquiv_mul]; rfl
      rw [hact, ← hc, map_smul, orthAct_o2ReflectSnd_c2CanonVec, neg_one_mul]
  refine ⟨|β₀|, ⟨⟨abs_nonneg β₀, abs_le.mpr hβ₀_mem⟩, ?_⟩, fun β ⟨hβ_mem, Q, hQ⟩ ↦ ?_⟩
  · by_cases h0 : 0 ≤ β₀
    · rw [abs_of_nonneg h0]; exact ⟨⟨R₀.1, R₀.2.1⟩, by rwa [← soActLinearIsometryEquiv_def]⟩
    · rw [abs_of_neg (not_le.mp h0)]; refine ⟨o2ReflectSnd * ⟨R₀.1, R₀.2.1⟩, ?_⟩
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hR₀
      refine Submodule.mem_span_singleton.mpr ⟨c, ?_⟩
      rw [orthActLinearIsometryEquiv_mul, LinearIsometryEquiv.trans_apply,
        ← soActLinearIsometryEquiv_def, ← hc, map_smul, orthAct_o2ReflectSnd_c2CanonVec]
  · obtain ⟨ε, hε, R, hR⟩ := hlift β Q hQ
    have hεβ_mem : ε * β ∈ Set.Icc (-1 : ℝ) 1 := by
      rcases hε with rfl | rfl <;> rw [Set.mem_Icc] <;>
        exact ⟨by linarith [hβ_mem.1, hβ_mem.2], by linarith [hβ_mem.1, hβ_mem.2]⟩
    have habs : |ε * β| = |β₀| := congrArg abs (hβ₀_uniq (ε * β) ⟨hεβ_mem, R, hR⟩)
    have hε_abs : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
    rwa [abs_mul, hε_abs, one_mul, abs_of_nonneg hβ_mem.1] at habs

/-! #### Lemma 4.2: Existence of canonical spanning vectors in `ℂ³` and `ℂ²` -/

private lemma exists_so2_mulVec_snd_eq_zero (a b : ℝ) :
    ∃ G : Matrix.specialOrthogonalGroup (Fin 2) ℝ, (G.1.mulVec ![a, b]) 1 = 0 := by
  by_cases hab : a ^ 2 + b ^ 2 = 0
  · have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    exact ⟨1, by simp [ha, hb]⟩
  · have hpos : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hab)
    let r := Real.sqrt (a ^ 2 + b ^ 2)
    have hr : 0 < r := Real.sqrt_pos.mpr hpos
    have hr_sq : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hpos.le
    refine ⟨⟨Matrix.of ![![a / r, b / r], ![-b / r, a / r]], ?_⟩, ?_⟩
    · rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff]; refine ⟨rfl, by simp [neg_div], ?_⟩
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hr.ne']; linarith
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero]; ring

private def so3Embed12 (G : Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨Matrix.of ![![1, 0, 0], ![0, G.1 0 0, G.1 0 1], ![0, G.1 1 0, G.1 1 1]], by
    obtain ⟨h00, h01, hsq⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp G.2
    have h10 : G.1 1 0 = -G.1 0 1 := by linarith
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, ← h00, h10] <;> nlinarith,
      by simp [Matrix.det_fin_three, ← h00, h10]; nlinarith⟩⟩

private lemma exists_so3_real_vec_in_span_e0 (x : Fin 3 → ℝ) :
    ∃ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      (R.1.mulVec x) 1 = 0 ∧ (R.1.mulVec x) 2 = 0 := by
  obtain ⟨G₁, hG₁⟩ := exists_so2_mulVec_snd_eq_zero (x 1) (x 2)
  let R₁ := so3Embed12 G₁; let x' := R₁.1.mulVec x
  have hx'2 : x' 2 = 0 := by
    simpa [x', R₁, so3Embed12, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Fin.sum_univ_two] using hG₁
  obtain ⟨G₂, hG₂⟩ := exists_so2_mulVec_snd_eq_zero (x' 0) (x' 1)
  let R₂ := so2BlockSucc G₂
  refine ⟨R₂ * R₁, ?_, ?_⟩
  · rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec]; change (R₂.1.mulVec x') 1 = 0
    simpa [R₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two] using hG₂
  · rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec]; change (R₂.1.mulVec x') 2 = 0
    simp [R₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hx'2]

private def so3BlockO2Det (Q : Matrix.orthogonalGroup (Fin 2) ℝ) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨Matrix.of ![![Q.1 0 0, Q.1 0 1, 0], ![Q.1 1 0, Q.1 1 1, 0], ![0, 0, Q.1.det]], by
    have hQ := (Matrix.mem_orthogonalGroup_iff _ _).mp Q.2
    have hdet_sq : Q.1.det ^ 2 = 1 := by
      rcases TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup Q.2 with hd | hd <;> simp [hd]
    have h00 : Q.1 0 0 * Q.1 0 0 + Q.1 0 1 * Q.1 0 1 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hQ 0) 0
    have h01 : Q.1 0 0 * Q.1 1 0 + Q.1 0 1 * Q.1 1 1 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hQ 0) 1
    have h11 : Q.1 1 0 * Q.1 1 0 + Q.1 1 1 * Q.1 1 1 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hQ 1) 1
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    refine ⟨?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, h00, h01, h11]
      · linarith
      · nlinarith [hdet_sq]
    · have hdet2 := Matrix.det_fin_two Q.1
      have hd3 : (Matrix.of ![![Q.1 0 0, Q.1 0 1, 0], ![Q.1 1 0, Q.1 1 1, 0],
          ![0, 0, Q.1.det]]).det = (Q.1 0 0 * Q.1 1 1 - Q.1 0 1 * Q.1 1 0) * Q.1.det := by
        simp [Matrix.det_fin_three]; ring
      rw [hd3, ← hdet2]; simpa [sq] using hdet_sq⟩

private lemma soAct_re {d : ℕ} (R : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (v : EuclideanSpace ℂ (Fin d)) (i : Fin d) :
    (soActLinearIsometryEquiv R v i).re = (R.1.mulVec (fun j ↦ (v j).re)) i := by
  rw [soActLinearIsometryEquiv_apply_coord]; simp [Matrix.mulVec, dotProduct]

private lemma soAct_im {d : ℕ} (R : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (v : EuclideanSpace ℂ (Fin d)) (i : Fin d) :
    (soActLinearIsometryEquiv R v i).im = (R.1.mulVec (fun j ↦ (v j).im)) i := by
  rw [soActLinearIsometryEquiv_apply_coord]; simp [Matrix.mulVec, dotProduct]

/-- **Existence of canonical spanning vector in $\mathbb{C}^3$ up to $\mathrm{SO}(3)$**: for every
nonzero vector $v \in \mathbb{C}^3$, there exist $c \in \mathbb{C}$, $R \in \mathrm{SO}(3)$, and
$\beta \in [0, 1]$ such that $c \cdot R v = (1, i\beta, 0)^t$. -/
theorem exists_so3_smul_eq_c3CanonVec {v : EuclideanSpace ℂ (Fin 3)} (hv : v ≠ 0) :
    ∃ (c : ℂ) (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (β : ℝ),
      β ∈ Set.Icc (0 : ℝ) 1 ∧ c • soActLinearIsometryEquiv R v = c3CanonVec β := by
  let x : Fin 3 → ℝ := fun i ↦ (v i).re; let y : Fin 3 → ℝ := fun i ↦ (v i).im
  obtain ⟨R₁, hx1, hx2⟩ := exists_so3_real_vec_in_span_e0 x
  let x' := R₁.1.mulVec x; let y' := R₁.1.mulVec y
  obtain ⟨G₂, hy2⟩ := exists_so2_mulVec_snd_eq_zero (y' 1) (y' 2)
  let R₂ := so3Embed12 G₂; let R₁₂ := R₂ * R₁; let w := soActLinearIsometryEquiv R₁₂ v
  have hw_ne : w ≠ 0 := (soActLinearIsometryEquiv R₁₂).map_ne_zero_iff.mpr hv
  have hw2 : w 2 = 0 := by
    have hx'1 : x' 1 = 0 := hx1; have hx'2 : x' 2 = 0 := hx2
    apply Complex.ext
    · rw [Complex.zero_re]; change (soActLinearIsometryEquiv (R₂ * R₁) v 2).re = 0
      rw [soAct_re, Submonoid.coe_mul, ← Matrix.mulVec_mulVec]; change (R₂.1.mulVec x') 2 = 0
      simp [R₂, so3Embed12, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hx'1, hx'2]
    · rw [Complex.zero_im]; change (soActLinearIsometryEquiv (R₂ * R₁) v 2).im = 0
      rw [soAct_im, Submonoid.coe_mul, ← Matrix.mulVec_mulVec]; change (R₂.1.mulVec y') 2 = 0
      simpa [R₂, so3Embed12, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Fin.sum_univ_two] using hy2
  let u : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![w 0, w 1]
  have hu_ne : u ≠ 0 := fun hu0 ↦ hw_ne <| by
    ext i; fin_cases i
    · exact congrArg (fun z : EuclideanSpace ℂ (Fin 2) ↦ z 0) hu0
    · exact congrArg (fun z : EuclideanSpace ℂ (Fin 2) ↦ z 1) hu0
    · exact hw2
  obtain ⟨β, ⟨hβ_mem, Q, hQ⟩, -⟩ := existsUnique_o2_mem_span_c2CanonVec hu_ne
  obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.mp hQ
  have hμ_ne : μ ≠ 0 := by
    rintro rfl
    exact ((orthActLinearIsometryEquiv Q).map_ne_zero_iff.mpr hu_ne) (by simpa using hμ.symm)
  let R₃ := so3BlockO2Det Q
  refine ⟨μ⁻¹, R₃ * R₁₂, β, hβ_mem, ?_⟩
  have hact : soActLinearIsometryEquiv (R₃ * R₁₂) v = soActLinearIsometryEquiv R₃ w := by
    rw [soActLinearIsometryEquiv_mul]; rfl
  rw [hact]
  have hQu : μ⁻¹ • orthActLinearIsometryEquiv Q u = c2CanonVec β := by
    rw [← hμ, inv_smul_smul₀ hμ_ne]
  ext i
  rw [PiLp.smul_apply, smul_eq_mul, soActLinearIsometryEquiv_apply_coord, Fin.sum_univ_three]
  fin_cases i
  · have h0 := congrArg (fun z : EuclideanSpace ℂ (Fin 2) ↦ z 0) hQu
    rw [PiLp.smul_apply, smul_eq_mul, orthActLinearIsometryEquiv_apply_coord, Fin.sum_univ_two,
      c2CanonVec_zero] at h0
    simpa [R₃, so3BlockO2Det, u] using h0
  · have h1 := congrArg (fun z : EuclideanSpace ℂ (Fin 2) ↦ z 1) hQu
    rw [PiLp.smul_apply, smul_eq_mul, orthActLinearIsometryEquiv_apply_coord, Fin.sum_univ_two,
      c2CanonVec_one] at h1
    simpa [R₃, so3BlockO2Det, u] using h1
  · simp [R₃, so3BlockO2Det, hw2]

/-- **Existence of canonical spanning vector in $\mathbb{C}^2$ up to $\mathrm{SO}(2)$**: for every
nonzero vector $v \in \mathbb{C}^2$, there exist $c \in \mathbb{C}$, $R \in \mathrm{SO}(2)$, and
$\beta \in [-1, 1]$ such that $c \cdot R v = (1, i\beta)^t$. -/
theorem exists_so2_smul_eq_c2CanonVec {v : EuclideanSpace ℂ (Fin 2)} (hv : v ≠ 0) :
    ∃ (c : ℂ) (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ) (β : ℝ),
      β ∈ Set.Icc (-1 : ℝ) 1 ∧ c • soActLinearIsometryEquiv R v = c2CanonVec β := by
  obtain ⟨β, ⟨hβ_mem, R, hR⟩, -⟩ := existsUnique_so2_mem_span_c2CanonVec hv
  obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.mp hR
  have hμ_ne : μ ≠ 0 := by
    rintro rfl
    exact ((soActLinearIsometryEquiv R).map_ne_zero_iff.mpr hv) (by simpa using hμ.symm)
  exact ⟨μ⁻¹, R, β, hβ_mem, by rw [← hμ, inv_smul_smul₀ hμ_ne]⟩

/-! #### Lemmas 4.4 and 4.3: Stabilizers and uniqueness of canonical vectors -/

/-- **Uniqueness and stabilizer of canonical vectors in $\mathbb{C}^2$ under $\mathrm{SO}(2)$**:
for $\beta, \beta' \in [-1, 1]$, $c \in \mathbb{C}$, and $R \in \mathrm{SO}(2)$, one has
$c \cdot R (1, i\beta)^t = (1, i\beta')^t$ if and only if $\beta = \beta'$ and either
(a) $\beta = \pm 1$, $c = x + iy \in S^1$, and
$R = \begin{pmatrix} x & -\beta y \\ \beta y & x \end{pmatrix}$, or
(b) $\beta \in (-1, 1)$, $c = \pm 1$, and $R = c I_2$. -/
theorem smul_so2_c2CanonVec_eq_iff {β β' : ℝ} (hβ : β ∈ Set.Icc (-1 : ℝ) 1)
    (hβ' : β' ∈ Set.Icc (-1 : ℝ) 1) (c : ℂ) (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    c • soActLinearIsometryEquiv R (c2CanonVec β) = c2CanonVec β' ↔
      β = β' ∧
        (((β = 1 ∨ β = -1) ∧ ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧ c = ↑x + Complex.I * ↑y ∧
            R.1 = Matrix.of ![![x, -β * y], ![β * y, x]]) ∨
          (β ∈ Set.Ioo (-1 : ℝ) 1 ∧ ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ c = ↑ε ∧
            R.1 = ε • (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have hm_eq : c * (((R.1 0 0 : ℂ) + Complex.I * (R.1 0 1 : ℂ)) * (1 + β)) = 1 + β' := by
      have hm := congrArg cayleyMinus heq
      rwa [cayleyMinus_smul, cayleyMinus_so2, cayleyMinus_c2CanonVec,
        cayleyMinus_c2CanonVec] at hm
    have hp_eq : c * (((R.1 0 0 : ℂ) - Complex.I * (R.1 0 1 : ℂ)) * (1 - β)) = 1 - β' := by
      have hp := congrArg cayleyPlus heq
      rwa [cayleyPlus_smul, cayleyPlus_so2, cayleyPlus_c2CanonVec,
        cayleyPlus_c2CanonVec] at hp
    have hm_norm : ‖c‖ * (1 + β) = 1 + β' := by
      have hn := congrArg norm hm_eq
      rwa [norm_mul, norm_mul, norm_so2_unit_add, one_mul, norm_one_add_ofReal hβ.1,
        norm_one_add_ofReal hβ'.1] at hn
    have hp_norm : ‖c‖ * (1 - β) = 1 - β' := by
      have hn := congrArg norm hp_eq
      rwa [norm_mul, norm_mul, norm_so2_unit_sub, one_mul, norm_one_sub_ofReal hβ.2,
        norm_one_sub_ofReal hβ'.2] at hn
    have hsum_norm := congrArg₂ (· + ·) hm_norm hp_norm
    have hc_norm : ‖c‖ = 1 := by linarith
    rw [hc_norm, one_mul] at hm_norm
    have hβ_eq : β = β' := by linarith
    subst hβ_eq
    obtain ⟨h00, h01, hsq⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp R.2
    have h10 : R.1 1 0 = -R.1 0 1 := by linarith
    have hc_re_im : c = ↑c.re + Complex.I * ↑c.im := by
      rw [mul_comm Complex.I, Complex.re_add_im]
    have hc_sq : c.re ^ 2 + c.im ^ 2 = 1 := by
      have hn : Complex.normSq c = 1 := by rw [Complex.normSq_eq_norm_sq, hc_norm, one_pow]
      simpa [Complex.normSq_apply, sq] using hn
    have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc_norm]; exact one_ne_zero)
    refine ⟨rfl, ?_⟩
    by_cases hβ1 : β = 1 ∨ β = -1
    · left
      refine ⟨hβ1, c.re, c.im, hc_sq, hc_re_im, ?_⟩
      have hconj : c * conj c = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc_norm, one_pow, Complex.ofReal_one]
      rcases hβ1 with rfl | rfl
      · have h2 : (1 + ((1 : ℝ) : ℂ)) ≠ 0 := by norm_num
        have hz_eq : (R.1 0 0 : ℂ) + Complex.I * (R.1 0 1 : ℂ) = conj c :=
          mul_left_cancel₀ hc_ne
            ((mul_right_cancel₀ h2 (by rw [mul_assoc, hm_eq, one_mul])).trans hconj.symm)
        have hx : R.1 0 0 = c.re := by simpa using congrArg Complex.re hz_eq
        have hy : R.1 0 1 = -c.im := by simpa using congrArg Complex.im hz_eq
        ext i j
        fin_cases i <;> fin_cases j <;> simp [← h00, h10, hx, hy]
      · have h2 : (1 - ((-1 : ℝ) : ℂ)) ≠ 0 := by norm_num
        have hz_eq : (R.1 0 0 : ℂ) - Complex.I * (R.1 0 1 : ℂ) = conj c :=
          mul_left_cancel₀ hc_ne
            ((mul_right_cancel₀ h2 (by rw [mul_assoc, hp_eq, one_mul])).trans hconj.symm)
        have hx : R.1 0 0 = c.re := by simpa using congrArg Complex.re hz_eq
        have hy : R.1 0 1 = c.im := by
          have him := congrArg Complex.im hz_eq; simp at him; linarith
        ext i j
        fin_cases i <;> fin_cases j <;> simp [← h00, h10, hx, hy]
    · right
      push Not at hβ1
      have hβ_ioo : β ∈ Set.Ioo (-1 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hβ.1 hβ1.2.symm, lt_of_le_of_ne hβ.2 hβ1.1⟩
      have h1add_ne : (1 + (β : ℂ)) ≠ 0 := by
        exact_mod_cast (show (0 : ℝ) < 1 + β by linarith [hβ_ioo.1]).ne'
      have h1sub_ne : (1 - (β : ℂ)) ≠ 0 := by
        exact_mod_cast (show (0 : ℝ) < 1 - β by linarith [hβ_ioo.2]).ne'
      have hcz1 : c * ((R.1 0 0 : ℂ) + Complex.I * (R.1 0 1 : ℂ)) = 1 :=
        mul_right_cancel₀ h1add_ne (by rw [mul_assoc, hm_eq, one_mul])
      have hcz2 : c * ((R.1 0 0 : ℂ) - Complex.I * (R.1 0 1 : ℂ)) = 1 :=
        mul_right_cancel₀ h1sub_ne (by rw [mul_assoc, hp_eq, one_mul])
      have hz_eq := mul_left_cancel₀ hc_ne (hcz1.trans hcz2.symm)
      have hR01 : R.1 0 1 = 0 := by
        have him := congrArg Complex.im hz_eq; simp at him; linarith
      have hR00_sq : R.1 0 0 ^ 2 = 1 := by rw [hR01] at hsq; simpa using hsq
      have hR00_cases : R.1 0 0 = 1 ∨ R.1 0 0 = -1 := sq_eq_one_iff.mp hR00_sq
      refine ⟨hβ_ioo, R.1 0 0, hR00_cases, ?_, ?_⟩
      · rcases hR00_cases with h1 | hm1
        · simp [h1, hR01] at hcz1; simp [h1, hcz1]
        · simp [hm1, hR01] at hcz1
          rw [hm1, Complex.ofReal_neg, Complex.ofReal_one]
          linear_combination -hcz1
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [← h00, h10, hR01]
  · rintro ⟨rfl, hcases⟩
    rcases hcases with ⟨hβ1, x, y, hxy, rfl, hR⟩ | ⟨_, ε, hε, rfl, hR⟩
    · rcases hβ1 with rfl | rfl <;> {
        ext i
        rw [PiLp.smul_apply, smul_eq_mul, soActLinearIsometryEquiv_apply_coord, Fin.sum_univ_two,
          hR]
        fin_cases i <;> (apply Complex.ext <;> simp <;> linarith [hxy]) }
    · rcases hε with rfl | rfl <;> {
        ext i
        rw [PiLp.smul_apply, smul_eq_mul, soActLinearIsometryEquiv_apply_coord, Fin.sum_univ_two,
          hR]
        fin_cases i <;> (apply Complex.ext <;> simp) }

private lemma smul_so3_c3CanonVec_zero_mp {β' : ℝ}
    (c : ℂ) (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (heq : c • soActLinearIsometryEquiv R (c3CanonVec 0) = c3CanonVec β') :
    0 = β' ∧ ∃ (ε : ℝ) (Q : Matrix.orthogonalGroup (Fin 2) ℝ),
      (ε = 1 ∨ ε = -1) ∧ c = ↑ε ∧ Q.1.det = ε ∧
      R.1 = Matrix.of ![![ε, 0, 0], ![0, Q.1 0 0, Q.1 0 1], ![0, Q.1 1 0, Q.1 1 1]] := by
  have hrow0 := congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 0) heq
  have hrow1 := congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 1) heq
  have hrow2 := congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 2) heq
  rw [PiLp.smul_apply, smul_eq_mul, soActLinearIsometryEquiv_apply_coord, Fin.sum_univ_three]
    at hrow0 hrow1 hrow2
  simp only [c3CanonVec_zero, c3CanonVec_one, c3CanonVec_two, Complex.ofReal_zero, mul_one,
    mul_zero, add_zero] at hrow0 hrow1 hrow2
  have hc_ne : c ≠ 0 := by rintro rfl; simp at hrow0
  have hR00_ne : R.1 0 0 ≠ 0 := fun h0 ↦ by simp [h0] at hrow0
  have hcim : c.im = 0 := by
    have him := congrArg Complex.im hrow0
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
      Complex.one_im] at him
    exact (mul_eq_zero.mp him).resolve_right hR00_ne
  have hR10 : R.1 1 0 = 0 := by
    have hre1 := congrArg Complex.re hrow1
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, sub_zero, zero_mul, sub_self] at hre1
    exact (mul_eq_zero.mp hre1).resolve_left fun h0 ↦ hc_ne (Complex.ext h0 hcim)
  have hR20 : R.1 2 0 = 0 :=
    Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hrow2).resolve_left hc_ne)
  have hβ'0 : β' = 0 := by simpa [hR10] using hrow1
  subst hβ'0
  have hR_orth_row := (Matrix.mem_orthogonalGroup_iff _ _).mp R.2.1
  have hR_orth_col := (Matrix.mem_orthogonalGroup_iff' _ _).mp R.2.1
  have hcol0_sq : R.1 0 0 ^ 2 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three, hR10, hR20, sq] using
      congrFun (congrFun hR_orth_col 0) 0
  have hrow0_sq : R.1 0 0 ^ 2 + R.1 0 1 ^ 2 + R.1 0 2 ^ 2 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using congrFun (congrFun hR_orth_row 0) 0
  have hR01 : R.1 0 1 = 0 := by nlinarith [sq_nonneg (R.1 0 1), sq_nonneg (R.1 0 2)]
  have hR02 : R.1 0 2 = 0 := by nlinarith [sq_nonneg (R.1 0 1), sq_nonneg (R.1 0 2)]
  let Qmat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![R.1 1 1, R.1 1 2], ![R.1 2 1, R.1 2 2]]
  have hQ_orth : Qmat ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]; ext i j; fin_cases i <;> fin_cases j
    · simpa [Qmat, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three, hR10] using
        congrFun (congrFun hR_orth_row 1) 1
    · simpa [Qmat, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three, hR10, hR20] using
        congrFun (congrFun hR_orth_row 1) 2
    · simpa [Qmat, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three, hR10, hR20] using
        congrFun (congrFun hR_orth_row 2) 1
    · simpa [Qmat, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three, hR20] using
        congrFun (congrFun hR_orth_row 2) 2
  have hε_cases : R.1 0 0 = 1 ∨ R.1 0 0 = -1 := sq_eq_one_iff.mp hcol0_sq
  have hc_eq : c = ↑(R.1 0 0) := by
    rcases hε_cases with h1 | hm1
    · rw [h1, Complex.ofReal_one, mul_one] at hrow0
      rw [h1, Complex.ofReal_one]; exact hrow0
    · rw [hm1, Complex.ofReal_neg, Complex.ofReal_one] at hrow0 ⊢
      linear_combination -hrow0
  have hdet_R : R.1.det = R.1 0 0 * Qmat.det := by
    simp only [Qmat, Matrix.det_fin_three, Matrix.det_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hR01, hR02]; ring
  have hR_det : R.1.det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp R.2).2
  have hQ_det : Qmat.det = R.1 0 0 := by
    have h1 : R.1 0 0 * Qmat.det = 1 := hdet_R ▸ hR_det
    rcases hε_cases with hpos | hneg
    · rw [hpos] at h1 ⊢; linarith
    · rw [hneg] at h1 ⊢; linarith
  refine ⟨rfl, R.1 0 0, ⟨Qmat, hQ_orth⟩, hε_cases, hc_eq, hQ_det, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [Qmat, hR01, hR02, hR10, hR20]

private def flipCol1SO2 {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ) (hdet : Q.det = -1) :
    Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
  ⟨Matrix.of ![![Q 0 0, -Q 0 1], ![Q 1 0, -Q 1 1]], by
    have hQr := (Matrix.mem_orthogonalGroup_iff _ _).mp hQ
    have h00 : Q 0 0 * Q 0 0 + Q 0 1 * Q 0 1 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hQr 0) 0
    have h01 : Q 0 0 * Q 1 0 + Q 0 1 * Q 1 1 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hQr 0) 1
    have h11 : Q 1 0 * Q 1 0 + Q 1 1 * Q 1 1 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hQr 1) 1
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two, h00]
      · simp [Matrix.mul_apply, Fin.sum_univ_two, h01]
      · simp [Matrix.mul_apply, Fin.sum_univ_two]; linarith
      · simp [Matrix.mul_apply, Fin.sum_univ_two, h11]
    · have hd2 := Matrix.det_fin_two Q
      simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith⟩

private lemma smul_so3_c3CanonVec_pos_mp {β β' : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hβ' : β' ∈ Set.Icc (0 : ℝ) 1) (hβ0 : β ≠ 0)
    (c : ℂ) (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (heq : c • soActLinearIsometryEquiv R (c3CanonVec β) = c3CanonVec β') :
    β = β' ∧
      ((β = 1 ∧ ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧ c = ↑x + Complex.I * ↑y ∧
          R.1 = Matrix.of ![![x, -y, 0], ![y, x, 0], ![0, 0, 1]]) ∨
        (β ∈ Set.Ioo (0 : ℝ) 1 ∧ ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ c = ↑ε ∧
          R.1 = Matrix.of ![![ε, 0, 0], ![0, ε, 0], ![0, 0, 1]])) := by
  have hβ_pos : 0 < β := lt_of_le_of_ne hβ.1 (Ne.symm hβ0)
  have hrow0 := congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 0) heq
  have hrow1 := congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 1) heq
  have hrow2 := congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 2) heq
  rw [PiLp.smul_apply, smul_eq_mul, soActLinearIsometryEquiv_apply_coord, Fin.sum_univ_three]
    at hrow0 hrow1 hrow2
  simp only [c3CanonVec_zero, c3CanonVec_one, c3CanonVec_two, mul_one, mul_zero, add_zero]
    at hrow0 hrow1 hrow2
  have hc_ne : c ≠ 0 := by rintro rfl; simp at hrow0
  have h2_zero : (R.1 2 0 : ℂ) + (R.1 2 1 : ℂ) * (Complex.I * ↑β) = 0 :=
    (mul_eq_zero.mp hrow2).resolve_left hc_ne
  have hR20 : R.1 2 0 = 0 := by simpa using congrArg Complex.re h2_zero
  have hR21 : R.1 2 1 = 0 := by
    have him := congrArg Complex.im h2_zero
    simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, add_zero] at him
    exact (mul_eq_zero.mp him).resolve_right hβ0
  have hR_orth_row := (Matrix.mem_orthogonalGroup_iff _ _).mp R.2.1
  have hR_orth_col := (Matrix.mem_orthogonalGroup_iff' _ _).mp R.2.1
  have hrow2_sq : R.1 2 2 ^ 2 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three, hR20, hR21, sq] using
      congrFun (congrFun hR_orth_row 2) 2
  have hcol2_sq : R.1 0 2 ^ 2 + R.1 1 2 ^ 2 + R.1 2 2 ^ 2 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using congrFun (congrFun hR_orth_col 2) 2
  have hR02 : R.1 0 2 = 0 := by nlinarith [sq_nonneg (R.1 0 2), sq_nonneg (R.1 1 2)]
  have hR12 : R.1 1 2 = 0 := by nlinarith [sq_nonneg (R.1 0 2), sq_nonneg (R.1 1 2)]
  let Qmat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![R.1 0 0, R.1 0 1], ![R.1 1 0, R.1 1 1]]
  have hQ_orth : Qmat ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]; ext i j; fin_cases i <;> fin_cases j
    · simpa [Qmat, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three, hR02] using
        congrFun (congrFun hR_orth_row 0) 0
    · simpa [Qmat, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three, hR02, hR12] using
        congrFun (congrFun hR_orth_row 0) 1
    · simpa [Qmat, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three, hR02, hR12] using
        congrFun (congrFun hR_orth_row 1) 0
    · simpa [Qmat, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three, hR12] using
        congrFun (congrFun hR_orth_row 1) 1
  have hdet_R : R.1.det = Qmat.det * R.1 2 2 := by
    simp only [Qmat, Matrix.det_fin_three, Matrix.det_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hR20, hR21]; ring
  have hR_det : R.1.det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp R.2).2
  have hR22_one : R.1 2 2 = 1 := by
    rcases sq_eq_one_iff.mp hrow2_sq with h1 | hm1
    · exact h1
    · exfalso
      have hQ_det : Qmat.det = -1 := by rw [hdet_R, hm1] at hR_det; linarith
      let Q' := flipCol1SO2 hQ_orth hQ_det
      have hQ'_eq : c • soActLinearIsometryEquiv Q' (c2CanonVec (-β)) = c2CanonVec β' := by
        ext i; rw [PiLp.smul_apply, smul_eq_mul, soActLinearIsometryEquiv_apply_coord,
          Fin.sum_univ_two]
        fin_cases i <;> [simpa [Q', flipCol1SO2, Qmat] using hrow0;
          simpa [Q', flipCol1SO2, Qmat] using hrow1]
      have hnegβ_mem : -β ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hβ.2], by linarith [hβ.1]⟩
      have hβ'_mem : β' ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hβ'.1], hβ'.2⟩
      linarith [((smul_so2_c2CanonVec_eq_iff hnegβ_mem hβ'_mem c Q').mp hQ'_eq).1, hβ_pos, hβ'.1]
  have hQ_det : Qmat.det = 1 := by rw [hdet_R, hR22_one, mul_one] at hR_det; exact hR_det
  let Qso : Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
    ⟨Qmat, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨hQ_orth, hQ_det⟩⟩
  have hQso_eq : c • soActLinearIsometryEquiv Qso (c2CanonVec β) = c2CanonVec β' := by
    ext i; rw [PiLp.smul_apply, smul_eq_mul, soActLinearIsometryEquiv_apply_coord, Fin.sum_univ_two]
    fin_cases i <;> [simpa [Qso, Qmat] using hrow0; simpa [Qso, Qmat] using hrow1]
  have hβ_mem2 : β ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hβ.1], hβ.2⟩
  have hβ'_mem2 : β' ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hβ'.1], hβ'.2⟩
  obtain ⟨rfl, hso2_cases⟩ := (smul_so2_c2CanonVec_eq_iff hβ_mem2 hβ'_mem2 c Qso).mp hQso_eq
  refine ⟨rfl, ?_⟩
  rcases hso2_cases with ⟨hβ1, x, y, hxy, hc_eq, hQmat⟩ | ⟨hβ_ioo, ε, hε, hc_eq, hQmat⟩
  · have hβ_eq1 : β = 1 := hβ1.resolve_right (by linarith); subst hβ_eq1
    left; refine ⟨rfl, x, y, hxy, hc_eq, ?_⟩
    have h00 : R.1 0 0 = x := by simpa [Qso, Qmat] using congrFun (congrFun hQmat 0) 0
    have h01 : R.1 0 1 = -y := by simpa [Qso, Qmat] using congrFun (congrFun hQmat 0) 1
    have h10 : R.1 1 0 = y := by simpa [Qso, Qmat] using congrFun (congrFun hQmat 1) 0
    have h11 : R.1 1 1 = x := by simpa [Qso, Qmat] using congrFun (congrFun hQmat 1) 1
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [h00, h01, h10, h11, hR02, hR12, hR20, hR21, hR22_one]
  · right; refine ⟨⟨hβ_pos, hβ_ioo.2⟩, ε, hε, hc_eq, ?_⟩
    have h00 : R.1 0 0 = ε := by simpa [Qso, Qmat] using congrFun (congrFun hQmat 0) 0
    have h01 : R.1 0 1 = 0 := by simpa [Qso, Qmat] using congrFun (congrFun hQmat 0) 1
    have h10 : R.1 1 0 = 0 := by simpa [Qso, Qmat] using congrFun (congrFun hQmat 1) 0
    have h11 : R.1 1 1 = ε := by simpa [Qso, Qmat] using congrFun (congrFun hQmat 1) 1
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [h00, h01, h10, h11, hR02, hR12, hR20, hR21, hR22_one]

/-- **Uniqueness and stabilizer of canonical vectors in $\mathbb{C}^3$ under $\mathrm{SO}(3)$**:
for $\beta, \beta' \in [0, 1]$, $c \in \mathbb{C}$, and $R \in \mathrm{SO}(3)$, one has
$c \cdot R (1, i\beta, 0)^t = (1, i\beta', 0)^t$ if and only if $\beta = \beta'$ and one of the
following holds:
(a) $\beta = 1$, $c = x + iy \in S^1$, and
$R = \begin{pmatrix} x & -y & 0 \\ y & x & 0 \\ 0 & 0 & 1 \end{pmatrix}$;
(b) $\beta \in (0, 1)$, $c = \pm 1$, and $R = \mathrm{diag}(c, c, 1)$;
(c) $\beta = 0$, $c = \pm 1$, and $R = \mathrm{diag}(c, Q)$ for some $Q \in \mathrm{O}(2)$ with
$\det Q = c$. -/
theorem smul_so3_c3CanonVec_eq_iff {β β' : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hβ' : β' ∈ Set.Icc (0 : ℝ) 1) (c : ℂ) (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    c • soActLinearIsometryEquiv R (c3CanonVec β) = c3CanonVec β' ↔
      β = β' ∧
        ((β = 1 ∧ ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧ c = ↑x + Complex.I * ↑y ∧
            R.1 = Matrix.of ![![x, -y, 0], ![y, x, 0], ![0, 0, 1]]) ∨
          (β ∈ Set.Ioo (0 : ℝ) 1 ∧ ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ c = ↑ε ∧
            R.1 = Matrix.of ![![ε, 0, 0], ![0, ε, 0], ![0, 0, 1]]) ∨
          (β = 0 ∧ ∃ (ε : ℝ) (Q : Matrix.orthogonalGroup (Fin 2) ℝ),
            (ε = 1 ∨ ε = -1) ∧ c = ↑ε ∧ Q.1.det = ε ∧
            R.1 = Matrix.of ![![ε, 0, 0], ![0, Q.1 0 0, Q.1 0 1], ![0, Q.1 1 0, Q.1 1 1]])) := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · by_cases hβ0 : β = 0
    · subst hβ0; obtain ⟨h0, hex⟩ := smul_so3_c3CanonVec_zero_mp c R heq
      exact ⟨h0, Or.inr (Or.inr ⟨rfl, hex⟩)⟩
    · obtain ⟨h_eq, ha | hb⟩ := smul_so3_c3CanonVec_pos_mp hβ hβ' hβ0 c R heq
      · exact ⟨h_eq, Or.inl ha⟩
      · exact ⟨h_eq, Or.inr (Or.inl hb)⟩
  · rintro ⟨rfl, ⟨rfl, x, y, hxy, rfl, hR⟩ | ⟨_, ε, hε, rfl, hR⟩ | ⟨rfl, ε, Q, hε, rfl, _, hR⟩⟩
    · ext i; rw [PiLp.smul_apply, smul_eq_mul, soActLinearIsometryEquiv_apply_coord,
        Fin.sum_univ_three, hR]
      fin_cases i <;> (apply Complex.ext <;> simp <;> linarith [hxy])
    · rcases hε with rfl | rfl <;> {
        ext i; rw [PiLp.smul_apply, smul_eq_mul, soActLinearIsometryEquiv_apply_coord,
          Fin.sum_univ_three, hR]; fin_cases i <;> (apply Complex.ext <;> simp) }
    · rcases hε with rfl | rfl <;> {
        ext i; rw [PiLp.smul_apply, smul_eq_mul, soActLinearIsometryEquiv_apply_coord,
          Fin.sum_univ_three, hR]; fin_cases i <;> (apply Complex.ext <;> simp) }

end CanonicalLines

/-! ### 4. Canonical Phase and Sign Normalization Helpers -/

section PhaseSignNormalization

/-- Canonical half-plane predicate $\arg(z) \in [0, \pi)$, using Mathlib's convention
`Complex.arg 0 = 0`. -/
def InArgHalfPlane (z : ℂ) : Prop :=
  0 ≤ z.arg ∧ z.arg < Real.pi

/-- Definitional characterization of `InArgHalfPlane`. -/
theorem inArgHalfPlane_def (z : ℂ) :
    InArgHalfPlane z ↔ 0 ≤ z.arg ∧ z.arg < Real.pi := by
  rfl

/-- Coordinate characterization of `InArgHalfPlane`: a complex number lies in the half-plane
$\arg(z) \in [0, \pi)$ if and only if either $\mathrm{Im}(z) > 0$ or $\mathrm{Im}(z) = 0$ with
$\mathrm{Re}(z) \ge 0$. -/
@[grind =]
theorem inArgHalfPlane_iff (z : ℂ) :
    InArgHalfPlane z ↔ 0 < z.im ∨ (z.im = 0 ∧ 0 ≤ z.re) := by
  rw [inArgHalfPlane_def, Complex.arg_nonneg_iff, Complex.arg_lt_pi_iff]
  refine ⟨fun ⟨him, hre⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases lt_or_eq_of_le him with hpos | heq
    · exact Or.inl hpos
    · exact Or.inr ⟨heq.symm, hre.resolve_right (not_not.mpr heq.symm)⟩
  · rcases h with hpos | ⟨heq, hre⟩
    · exact ⟨hpos.le, Or.inr hpos.ne'⟩
    · exact ⟨heq.ge, Or.inl hre⟩

/-- Predicate that $z \in \mathbb{C}$ lies on the nonnegative real ray $[0, \infty)$. -/
def IsNonnegRealComplex (z : ℂ) : Prop := z.im = 0 ∧ 0 ≤ z.re

/-- Definitional characterization of `IsNonnegRealComplex`. -/
theorem isNonnegRealComplex_def (z : ℂ) : IsNonnegRealComplex z ↔ z.im = 0 ∧ 0 ≤ z.re := by rfl

/-- Coordinate characterization of `IsNonnegRealComplex`. -/
@[grind =]
theorem isNonnegRealComplex_iff (z : ℂ) : IsNonnegRealComplex z ↔ z.im = 0 ∧ 0 ≤ z.re :=
  isNonnegRealComplex_def z

/-- Predicate that $z \in \mathbb{C}$ lies on the positive real ray $(0, \infty)$. -/
def IsPosRealComplex (z : ℂ) : Prop := z.im = 0 ∧ 0 < z.re

/-- Definitional characterization of `IsPosRealComplex`. -/
theorem isPosRealComplex_def (z : ℂ) : IsPosRealComplex z ↔ z.im = 0 ∧ 0 < z.re := by rfl

/-- Coordinate characterization of `IsPosRealComplex`. -/
@[grind =]
theorem isPosRealComplex_iff (z : ℂ) : IsPosRealComplex z ↔ z.im = 0 ∧ 0 < z.re :=
  isPosRealComplex_def z

/-- `0` lies in the canonical argument half-plane `InArgHalfPlane`. -/
@[simp]
theorem inArgHalfPlane_zero : InArgHalfPlane 0 :=
  (inArgHalfPlane_iff 0).mpr (Or.inr ⟨Complex.zero_im, le_of_eq Complex.zero_re.symm⟩)

/-- `0` satisfies `IsNonnegRealComplex`. -/
@[simp]
theorem isNonnegRealComplex_zero : IsNonnegRealComplex 0 :=
  (isNonnegRealComplex_def 0).mpr ⟨Complex.zero_im, le_of_eq Complex.zero_re.symm⟩

/-- A coerced real number satisfies `IsNonnegRealComplex` iff it is nonnegative. -/
@[simp, grind =]
theorem isNonnegRealComplex_ofReal {r : ℝ} : IsNonnegRealComplex (r : ℂ) ↔ 0 ≤ r := by
  simp [isNonnegRealComplex_def]

/-- A coerced real number satisfies `IsPosRealComplex` iff it is positive. -/
@[simp, grind =]
theorem isPosRealComplex_ofReal {r : ℝ} : IsPosRealComplex (r : ℂ) ↔ 0 < r := by
  simp [isPosRealComplex_def]

/-- Every positive real complex number is a nonnegative real complex number. -/
theorem IsPosRealComplex.isNonnegRealComplex {z : ℂ} (hz : IsPosRealComplex z) :
    IsNonnegRealComplex z := ⟨hz.1, hz.2.le⟩

/-- Every positive real complex number is nonzero. -/
theorem IsPosRealComplex.ne_zero {z : ℂ} (hz : IsPosRealComplex z) : z ≠ 0 := fun h0 ↦ by
  have hre : z.re = 0 := by rw [h0]; exact Complex.zero_re
  linarith [hz.2]

/-- `IsPosRealComplex z` holds iff `IsNonnegRealComplex z` and `z ≠ 0`. -/
theorem isPosRealComplex_iff_isNonnegRealComplex_and_ne_zero (z : ℂ) :
    IsPosRealComplex z ↔ IsNonnegRealComplex z ∧ z ≠ 0 := by
  refine ⟨fun hz ↦ ⟨hz.isNonnegRealComplex, hz.ne_zero⟩, fun ⟨⟨him, hre⟩, hne⟩ ↦ ⟨him, ?_⟩⟩
  exact lt_of_le_of_ne hre fun h0 ↦ hne
    (Complex.ext (h0.symm.trans Complex.zero_re.symm) (him.trans Complex.zero_im.symm))

/-- Every nonnegative real complex number lies in `InArgHalfPlane`. -/
theorem IsNonnegRealComplex.inArgHalfPlane {z : ℂ} (hz : IsNonnegRealComplex z) :
    InArgHalfPlane z := (inArgHalfPlane_iff z).mpr (Or.inr hz)

/-- For every $z \in \mathbb{C}$, either $z$ or $-z$ lies in `InArgHalfPlane`. -/
theorem inArgHalfPlane_or_neg (z : ℂ) : InArgHalfPlane z ∨ InArgHalfPlane (-z) := by
  simp only [inArgHalfPlane_iff, Complex.neg_im, Complex.neg_re]
  rcases lt_trichotomy 0 z.im with him | him | him
  · exact Or.inl (Or.inl him)
  · rcases le_total 0 z.re with hre | hre
    · exact Or.inl (Or.inr ⟨him.symm, hre⟩)
    · exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
  · exact Or.inr (Or.inl (by linarith))

/-- For every $z \in \mathbb{C}$, there exists a sign $\varepsilon \in \{1, -1\}$ such that
$\varepsilon z$ lies in `InArgHalfPlane`. -/
theorem exists_sign_mul_inArgHalfPlane (z : ℂ) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ InArgHalfPlane (↑ε * z) := by
  rcases inArgHalfPlane_or_neg z with hz | hnz
  · exact ⟨1, Or.inl rfl, by simpa using hz⟩
  · exact ⟨-1, Or.inr rfl, by simpa using hnz⟩

/-- Only $0 \in \mathbb{C}$ satisfies both `InArgHalfPlane z` and `InArgHalfPlane (-z)`. -/
theorem eq_zero_of_inArgHalfPlane_of_neg {z : ℂ} (hz : InArgHalfPlane z)
    (hneg : InArgHalfPlane (-z)) : z = 0 := by
  rw [inArgHalfPlane_iff] at hz hneg
  simp only [Complex.neg_im, Complex.neg_re] at hneg
  apply Complex.ext
  · rw [Complex.zero_re]
    rcases hz with hpos | ⟨_, hre⟩ <;> rcases hneg with hn | ⟨_, hnre⟩ <;> linarith
  · rw [Complex.zero_im]
    rcases hz with hpos | ⟨him, _⟩ <;> rcases hneg with hn | ⟨_, _⟩ <;> linarith

/-- Two elements of `InArgHalfPlane` that agree up to sign are equal. -/
theorem eq_of_inArgHalfPlane_of_eq_or_eq_neg {z w : ℂ} (hz : InArgHalfPlane z)
    (hw : InArgHalfPlane w) (h : z = w ∨ z = -w) : z = w := by
  rcases h with rfl | rfl
  · rfl
  · have hw0 : w = 0 := eq_zero_of_inArgHalfPlane_of_neg hw hz
    simp [hw0]

/-- **$S^1$ phase normalization**: every complex number $z \in \mathbb{C}$ can be multiplied by a
unit-modulus scalar $c \in S^1$ so that $c z \in [0, \infty)$. -/
theorem exists_norm_eq_one_isNonnegRealComplex_mul (z : ℂ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ IsNonnegRealComplex (c * z) := by
  by_cases hz : z = 0
  · exact ⟨1, norm_one, by simp [hz]⟩
  · refine ⟨conj z / ‖z‖, ?_, ?_⟩
    · rw [norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm,
        div_self (norm_ne_zero_iff.mpr hz)]
    · have hprod : conj z / (‖z‖ : ℂ) * z = (‖z‖ : ℂ) := by
        have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
        rw [div_mul_eq_mul_div, mul_comm (conj z) z, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ hnz]
      rw [hprod]
      exact ⟨Complex.ofReal_im _, norm_nonneg z⟩

/-- **$S^1$ phase uniqueness on $(0, \infty)$**: if $c \in S^1$ carries a positive real complex
number $z \in (0, \infty)$ to another positive real complex number $c z \in (0, \infty)$, then
$c = 1$. -/
theorem eq_one_of_norm_eq_one_of_isPosRealComplex {c z : ℂ} (hc : ‖c‖ = 1)
    (hz : IsPosRealComplex z) (hcz : IsPosRealComplex (c * z)) : c = 1 := by
  obtain ⟨hz_im, hz_re⟩ := (isPosRealComplex_def z).mp hz
  obtain ⟨hcz_im, hcz_re⟩ := (isPosRealComplex_def (c * z)).mp hcz
  have hcim : c.im = 0 := by
    simp only [Complex.mul_im, hz_im, mul_zero, zero_add] at hcz_im
    exact (mul_eq_zero.mp hcz_im).resolve_right hz_re.ne'
  have hcre_pos : 0 < c.re := by
    simp only [Complex.mul_re, hz_im, mul_zero, sub_zero] at hcz_re
    exact pos_of_mul_pos_left hcz_re hz_re.le
  have hcre_sq : c.re ^ 2 = 1 := by
    have hn : Complex.normSq c = 1 := by rw [Complex.normSq_eq_norm_sq, hc, one_pow]
    simpa [Complex.normSq_apply, hcim, sq] using hn
  have hcre : c.re = 1 := (sq_eq_one_iff.mp hcre_sq).resolve_right (by linarith)
  exact Complex.ext (hcre.trans Complex.one_re.symm) (hcim.trans Complex.one_im.symm)

/-- If $z, w \in [0, \infty)$ satisfy $w = c z$ for some $c \in S^1$, then $z = w$. -/
theorem eq_of_isNonnegRealComplex_of_norm_eq_one_mul {c z w : ℂ} (hc : ‖c‖ = 1)
    (hz : IsNonnegRealComplex z) (hw : IsNonnegRealComplex w) (h : w = c * z) : z = w := by
  obtain ⟨hz_im, hz_re⟩ := (isNonnegRealComplex_def z).mp hz
  obtain ⟨hw_im, hw_re⟩ := (isNonnegRealComplex_def w).mp hw
  have hz_eq : (z.re : ℂ) = z :=
    Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans hz_im.symm)
  have hw_eq : (w.re : ℂ) = w :=
    Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans hw_im.symm)
  have hnorm_z : ‖z‖ = z.re :=
    (congrArg norm hz_eq.symm).trans (Complex.norm_of_nonneg hz_re)
  have hnorm_w : ‖w‖ = w.re :=
    (congrArg norm hw_eq.symm).trans (Complex.norm_of_nonneg hw_re)
  have hre : z.re = w.re := by
    rw [← hnorm_z, ← hnorm_w, h, norm_mul, hc, one_mul]
  exact Complex.ext hre (hz_im.trans hw_im.symm)

end PhaseSignNormalization


end Papers.arxiv_2507_15534
