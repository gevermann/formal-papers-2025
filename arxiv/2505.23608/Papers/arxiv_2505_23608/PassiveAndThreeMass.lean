module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Peichl, Matěj Kuře, Wim Michiels,
   Tomáš Vyhlídal, "Integrated design of system structure and delayed resonator towards
   efficient non-collocated vibration absorption", arXiv:2505.23608 (v1),
   https://arxiv.org/abs/2505.23608v1, DOI: https://doi.org/10.1016/j.jsv.2025.119101. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2505_23608.Defs
public import Papers.arxiv_2505_23608.StructuralAnalysis
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases

/-!
# Passive Regime Characteristics and Analytical Three-Mass Experimental Model

Steady-state passive absorber regime (`u(t) = 0`), analytical three-mass experimental model
(`d = 3`, absorber at `m₁`, target mass `m₂`), and positive-parameter counterexamples and
repairs for compiled-source indexing and algebraic misprints, verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_23608.vibratingExtendedBasis_errata_counterexample`: `d = 4` positive-chain
  refutation of Proposition 2's literal `e_{v,j}` indexing and boundary zero dimension.
- `Papers.arxiv_2505_23608.passiveAbsorberDenom`, `passiveDSM`, `passiveDSMActionReaction`,
  `passiveDSMActionReaction_isUnit`, `passive_phasor_balance_iff`, `passive_chain_displacement`,
  `passive_absorber_displacement`, `passive_linkEnergyMax_eq`, `passive_absorberLinkEnergyMax_eq`.
- `Papers.arxiv_2505_23608.threeMass_stoppedAbsorberForce`, `threeMass_targetStage_x1`,
  `threeMass_targetStage_x3`, `threeMass_linkEnergyMax_zero`, `threeMass_linkEnergyMax_one`,
  `threeMass_linkEnergyMax_two`, `threeMass_linkEnergyMax_three`,
  `threeMass_linkEnergyMax_indep_m1_m2_ma`, `threeMass_absorber_displacement`,
  `threeMass_control_phasor`.
- `Papers.arxiv_2505_23608.sec4_errata_eq82_x1_counterexample`,
  `sec4_errata_eq83_x3_counterexample`, `sec4_errata_eq89_control_counterexample`.

## Source correspondence

- `main_revised.tex` Section 2.2, line 450 (`proposition:potential-elastic-energies-links`,
  Eq. (36)): vibrating-subsystem extended basis counterexample.
- `main_revised.tex` Appendix A, lines 1306–1365 (`secap`): Eqs. (A.1)–(A.13).
- `main_revised.tex` Section 4, lines 859–916 (`section:case-study-experimental`): Eqs. (81)–(89)
  and nominal setup (`tab:experiment-decision-variables`); errata at lines 883 (Eq. 82), 884
  (Eq. 83), and 905 (Eq. 89).
-/

public section

namespace Papers.arxiv_2505_23608

open scoped Matrix ComplexConjugate

private theorem extendedBasis_dotProduct {d : ℕ} (i : Fin d) (v : Fin d → ℂ) :
    dotProduct (extendedBasis ℂ d (i.val + 1)) v = v i := by
  classical
  rw [dotProduct, Finset.sum_eq_single i (fun j _ hj ↦ by
    simp [show j.val ≠ i.val from fun h ↦ hj (Fin.ext h)])
    (fun hm ↦ (hm (Finset.mem_univ i)).elim)]; simp

private theorem linkExtension_eq_extendedBasis_dotProduct {d : ℕ} (v : Fin d → ℂ)
    (ℓ : Fin (d + 1)) :
    linkExtension v ℓ =
      dotProduct (extendedBasis ℂ d (ℓ.val + 1) - extendedBasis ℂ d ℓ.val) v := by
  rw [sub_dotProduct, linkExtension_def]; congr 1
  · split_ifs with h
    · exact (extendedBasis_dotProduct ⟨ℓ.val, h⟩ v).symm
    · rw [show ℓ.val = d by omega, dotProduct]
      exact (Finset.sum_eq_zero fun j _ ↦ by simp [j.isLt.ne]).symm
  · split_ifs with h
    · have hidx : (⟨ℓ.val - 1, by omega⟩ : Fin d).val + 1 = ℓ.val := by simp; omega
      simpa [hidx] using (extendedBasis_dotProduct ⟨ℓ.val - 1, by omega⟩ v).symm
    · rw [show ℓ.val = 0 by omega]; simp [dotProduct]

private theorem vecMulVec_mulVec_comm {d : ℕ} (u v x : Fin d → ℂ) :
    Matrix.vecMulVec u v *ᵥ x = (dotProduct v x) • u := by
  ext i; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem chainTridiagonal_entry_split {d : ℕ} (w : Fin (d + 1) → ℝ) (v : Fin d → ℂ)
    (i j : Fin d) :
    ((chainTridiagonal w).map Complex.ofReal i j) * v j =
      ((if i = j then (w i.castSucc : ℂ) * v j else 0) +
        (if j.val + 1 = i.val then -(w i.castSucc : ℂ) * v j else 0)) +
      ((if i = j then (w i.succ : ℂ) * v j else 0) +
        (if i.val + 1 = j.val then -(w i.succ : ℂ) * v j else 0)) := by
  simp only [Matrix.map_apply, chainTridiagonal_apply]
  split_ifs <;> try (have := congrArg Fin.val ‹i = j›; omega)
  · push_cast; ring
  · omega
  · push_cast; ring
  · rw [show j.castSucc = i.succ from Fin.ext (by simp; omega)]; push_cast; ring
  · push_cast; ring

private theorem chainTridiagonal_mulVec_apply {d : ℕ} (w : Fin (d + 1) → ℝ) (v : Fin d → ℂ)
    (i : Fin d) :
    ((chainTridiagonal w).map Complex.ofReal *ᵥ v) i =
      (w i.castSucc : ℂ) * linkExtension v i.castSucc -
        (w i.succ : ℂ) * linkExtension v i.succ := by
  classical
  rw [Matrix.mulVec, dotProduct]
  simp_rw [chainTridiagonal_entry_split w v i, Finset.sum_add_distrib]
  have hd1 : (∑ x : Fin d, if i = x then (w i.castSucc : ℂ) * v x else 0) =
      (w i.castSucc : ℂ) * v i := by simp
  have hd2 : (∑ x : Fin d, if i = x then (w i.succ : ℂ) * v x else 0) =
      (w i.succ : ℂ) * v i := by simp
  have hs1 : (∑ x : Fin d, if x.val + 1 = i.val then -(w i.castSucc : ℂ) * v x else 0) =
      -(w i.castSucc : ℂ) * (if h : 0 < i.val then v ⟨i.val - 1, by omega⟩ else 0) := by
    split_ifs with h0
    · rw [Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
      · have hval : (⟨i.val - 1, by omega⟩ : Fin d).val + 1 = i.val := by simp; omega
        simp only [hval, ↓reduceIte]
      · intro x _ hne
        split_ifs with h <;> [exact False.elim (hne (Fin.ext (by simp; omega))); rfl]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    · refine (Finset.sum_eq_zero fun x _ ↦ ?_).trans (mul_zero _).symm; split_ifs <;> [omega; rfl]
  have hs2 : (∑ x : Fin d, if i.val + 1 = x.val then -(w i.succ : ℂ) * v x else 0) =
      -(w i.succ : ℂ) * (if h : i.val + 1 < d then v ⟨i.val + 1, h⟩ else 0) := by
    split_ifs with hlt
    · rw [Finset.sum_eq_single ⟨i.val + 1, hlt⟩]
      · simp
      · intro x _ hne; split_ifs with h <;> [exact False.elim (hne (Fin.ext h.symm)); rfl]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    · refine (Finset.sum_eq_zero fun x _ ↦ ?_).trans (mul_zero _).symm
      split_ifs with h <;> [exact False.elim (hlt (h ▸ x.isLt)); rfl]
  rw [hd1, hd2, hs1, hs2, linkExtension_def, linkExtension_def]
  simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte, Fin.val_succ, Nat.succ_pos',
    Nat.add_sub_cancel, Fin.eta]; ring

private theorem star_dotProduct_chainTridiagonal {d : ℕ} (w : Fin (d + 1) → ℝ) (v : Fin d → ℂ) :
    dotProduct (star v) ((chainTridiagonal w).map Complex.ofReal *ᵥ v) =
      ((∑ ℓ : Fin (d + 1), w ℓ * ‖linkExtension v ℓ‖ ^ 2 : ℝ) : ℂ) := by
  rw [dotProduct]
  simp_rw [Pi.star_apply, RCLike.star_def, chainTridiagonal_mulVec_apply, mul_sub,
    Finset.sum_sub_distrib]
  let F₁ : Fin (d + 1) → ℂ := fun ℓ ↦
    (if h : ℓ.val < d then conj (v ⟨ℓ.val, h⟩) else 0) * ((w ℓ : ℂ) * linkExtension v ℓ)
  let F₂ : Fin (d + 1) → ℂ := fun ℓ ↦
    (if h : 0 < ℓ.val then conj (v ⟨ℓ.val - 1, by omega⟩) else 0) *
      ((w ℓ : ℂ) * linkExtension v ℓ)
  have hsum1 : (∑ i : Fin d, conj (v i) * ((w i.castSucc : ℂ) * linkExtension v i.castSucc)) =
      ∑ ℓ : Fin (d + 1), F₁ ℓ := by
    rw [Fin.sum_univ_castSucc, show F₁ (Fin.last d) = 0 by simp [F₁], add_zero]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [F₁]
  have hsum2 : (∑ i : Fin d, conj (v i) * ((w i.succ : ℂ) * linkExtension v i.succ)) =
      ∑ ℓ : Fin (d + 1), F₂ ℓ := by
    rw [Fin.sum_univ_succ, show F₂ 0 = 0 by simp [F₂], zero_add]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [F₂]
  rw [hsum1, hsum2, ← Finset.sum_sub_distrib, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hdiff : F₁ ℓ - F₂ ℓ = (w ℓ : ℂ) * (conj (linkExtension v ℓ) * linkExtension v ℓ) := by
    dsimp [F₁, F₂]; rw [linkExtension_def, map_sub]; split_ifs <;> (try simp) <;> ring
  rw [hdiff, Complex.conj_mul', Complex.ofReal_mul, Complex.ofReal_pow]

private theorem star_dotProduct_massMatrix {d : ℕ} (P : MassSpringChain d) (v : Fin d → ℂ) :
    dotProduct (star v) (P.massMatrix.map Complex.ofReal *ᵥ v) =
      ((∑ i : Fin d, P.mass i * ‖v i‖ ^ 2 : ℝ) : ℂ) := by
  classical
  rw [dotProduct, Complex.ofReal_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm])
    (fun hm ↦ (hm (Finset.mem_univ i)).elim)]
  simp only [Pi.star_apply, RCLike.star_def, Matrix.map_apply, MassSpringChain.massMatrix_apply,
    ↓reduceIte]
  rw [show conj (v i) * ((P.mass i : ℂ) * v i) = (P.mass i : ℂ) * (conj (v i) * v i) by ring,
    Complex.conj_mul', Complex.ofReal_mul, Complex.ofReal_pow]

private theorem vec_eq_zero_of_linkExtension_eq_zero {d : ℕ} {v : Fin d → ℂ}
    (h : ∀ ℓ : Fin (d + 1), linkExtension v ℓ = 0) : v = 0 := by
  suffices hnat : ∀ n : ℕ, (hn : n < d) → v ⟨n, hn⟩ = 0 by ext i; exact hnat i.val i.isLt
  intro n; induction n with
  | zero => intro hn; have h0 := h ⟨0, by omega⟩; rw [linkExtension_def] at h0; simpa [hn] using h0
  | succ n ih =>
    intro hn; have h1 := h ⟨n + 1, by omega⟩; rw [linkExtension_def] at h1
    simpa [hn, ih (by omega)] using h1

/-! ### Characteristics of the Passive Regime -/

/-- Complex passive absorber denominator `k_a - m_a ω² + i ω c_a`. -/
noncomputable def passiveAbsorberDenom (R : DelayedResonator) (ω : ℝ) : ℂ :=
  (R.stiffness : ℂ) - (R.mass : ℂ) * (ω : ℂ) ^ 2 + Complex.I * (ω : ℂ) * (R.damping : ℂ)

/-- Explicit formula for `passiveAbsorberDenom`. -/
theorem passiveAbsorberDenom_def (R : DelayedResonator) (ω : ℝ) :
    passiveAbsorberDenom R ω = (R.stiffness : ℂ) - (R.mass : ℂ) * (ω : ℂ) ^ 2 +
      Complex.I * (ω : ℂ) * (R.damping : ℂ) := by rfl

/-- Non-vanishing of `passiveAbsorberDenom R ω` for `0 < c_a` and `ω ≠ 0`. -/
theorem passiveAbsorberDenom_ne_zero (R : DelayedResonator) {ω : ℝ}
    (hc : 0 < R.damping) (hω : ω ≠ 0) : passiveAbsorberDenom R ω ≠ 0 := by
  intro hzero; have him := congrArg Complex.im hzero
  simp only [passiveAbsorberDenom_def, sq, Complex.add_im, Complex.sub_im, Complex.ofReal_im,
    Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.zero_im] at him
  exact mul_ne_zero hω hc.ne' (by linarith)

/-- Equivalence between the passive (`u⃗ = 0`) absorber equations and the explicit transfer
relations expressing `x⃗_a` and `f⃗_a` in terms of `x⃗_p`. -/
theorem passive_absorber_phasor_iff (R : DelayedResonator) {ω : ℝ}
    (hden : passiveAbsorberDenom R ω ≠ 0) (xpVec xaVec faVec : ℂ) :
    (-((R.mass : ℂ) * (ω : ℂ) ^ 2) * xaVec =
        (Complex.I * (ω : ℂ) * (R.damping : ℂ) + (R.stiffness : ℂ)) * (xpVec - xaVec) ∧
      faVec = -((R.mass : ℂ) * (ω : ℂ) ^ 2) * xaVec) ↔
      (xaVec = ((Complex.I * (ω : ℂ) * (R.damping : ℂ) + (R.stiffness : ℂ)) /
          passiveAbsorberDenom R ω) * xpVec ∧
        faVec = (-((R.mass : ℂ) * (ω : ℂ) ^ 2) *
          (Complex.I * (ω : ℂ) * (R.damping : ℂ) + (R.stiffness : ℂ)) /
            passiveAbsorberDenom R ω) * xpVec) := by
  set Z := Complex.I * (ω : ℂ) * (R.damping : ℂ) + (R.stiffness : ℂ)
  have hrew : -((R.mass : ℂ) * (ω : ℂ) ^ 2) * xaVec = Z * (xpVec - xaVec) ↔
      passiveAbsorberDenom R ω * xaVec = Z * xpVec := by
    rw [passiveAbsorberDenom_def]; dsimp [Z]; constructor <;> intro h <;> linear_combination h
  rw [hrew]; refine ⟨fun ⟨hxa, hfa⟩ ↦ ?_,
    fun ⟨hxa, hfa⟩ ↦ ⟨by rw [hxa]; field_simp [hden], by rw [hxa, hfa]; ring⟩⟩
  have hxa' : xaVec = (Z / passiveAbsorberDenom R ω) * xpVec := by
    field_simp [hden]; linear_combination hxa
  exact ⟨hxa', by rw [hfa, hxa']; ring⟩

/-- Passive dynamic stiffness matrix
`P(ω) = A(ω) + (m_a ω² (i ω c_a + k_a) / (k_a - m_a ω² + i ω c_a)) B_a e_pᵀ`. -/
noncomputable def passiveDSM {d : ℕ} (P : MassSpringChain d) (R : DelayedResonator)
    (p : Fin d) (ω : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  P.dynamicStiffness ω + (((R.mass : ℂ) * (ω : ℂ) ^ 2 *
    (Complex.I * (ω : ℂ) * (R.damping : ℂ) + (R.stiffness : ℂ))) / passiveAbsorberDenom R ω) •
      Matrix.vecMulVec (absorberInput ℂ p) (extendedBasis ℂ d (p.val + 1))

/-- Explicit formula for `passiveDSM`. -/
theorem passiveDSM_def {d : ℕ} (P : MassSpringChain d) (R : DelayedResonator)
    (p : Fin d) (ω : ℝ) :
    passiveDSM P R p ω = P.dynamicStiffness ω + (((R.mass : ℂ) * (ω : ℂ) ^ 2 *
      (Complex.I * (ω : ℂ) * (R.damping : ℂ) + (R.stiffness : ℂ))) / passiveAbsorberDenom R ω) •
        Matrix.vecMulVec (absorberInput ℂ p) (extendedBasis ℂ d (p.val + 1)) := by rfl

/-- Newtonian action-reaction passive dynamic stiffness matrix with minus sign on the rank-one
absorber impedance update, corresponding to action `-B_a f_a` on mass `m_p`. -/
noncomputable def passiveDSMActionReaction {d : ℕ} (P : MassSpringChain d) (R : DelayedResonator)
    (p : Fin d) (ω : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  P.dynamicStiffness ω - (((R.mass : ℂ) * (ω : ℂ) ^ 2 *
    (Complex.I * (ω : ℂ) * (R.damping : ℂ) + (R.stiffness : ℂ))) / passiveAbsorberDenom R ω) •
      Matrix.vecMulVec (absorberInput ℂ p) (extendedBasis ℂ d (p.val + 1))

/-- Explicit formula for `passiveDSMActionReaction`. -/
theorem passiveDSMActionReaction_def {d : ℕ} (P : MassSpringChain d) (R : DelayedResonator)
    (p : Fin d) (ω : ℝ) :
    passiveDSMActionReaction P R p ω = P.dynamicStiffness ω - (((R.mass : ℂ) * (ω : ℂ) ^ 2 *
      (Complex.I * (ω : ℂ) * (R.damping : ℂ) + (R.stiffness : ℂ))) / passiveAbsorberDenom R ω) •
        Matrix.vecMulVec (absorberInput ℂ p) (extendedBasis ℂ d (p.val + 1)) := by rfl

/-- Automatic invertibility of `passiveDSMActionReaction P R p ω` for physically positive chain
and absorber parameters at any nonzero excitation frequency `ω ≠ 0`. -/
theorem passiveDSMActionReaction_isUnit {d : ℕ} (P : MassSpringChain d) (R : DelayedResonator)
    (p : Fin d) {ω : ℝ} (hP : P.IsPhysicallyPositive) (hR : R.IsPhysicallyPositive)
    (hω : ω ≠ 0) : IsUnit (passiveDSMActionReaction P R p ω) := by
  classical
  obtain ⟨_, hcP, _⟩ := (MassSpringChain.isPhysicallyPositive_iff P).mp hP
  obtain ⟨_, hcR, _⟩ := (DelayedResonator.isPhysicallyPositive_iff R).mp hR
  have hnsq_pos : 0 < Complex.normSq (passiveAbsorberDenom R ω) :=
    Complex.normSq_pos.mpr (passiveAbsorberDenom_ne_zero R hcR hω)
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; intro hdet
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hquad : dotProduct (star v) (passiveDSMActionReaction P R p ω *ᵥ v) = 0 := by
    rw [hv_zero, dotProduct_zero]
  have hrank1 : dotProduct (star v)
      (Matrix.vecMulVec (absorberInput ℂ p) (extendedBasis ℂ d (p.val + 1)) *ᵥ v) =
      ((‖v p‖ ^ 2 : ℝ) : ℂ) := by
    rw [vecMulVec_mulVec_comm, extendedBasis_dotProduct, dotProduct_smul, smul_eq_mul]
    have hstar : dotProduct (star v) (absorberInput ℂ p) = conj (v p) := by
      rw [dotProduct, Finset.sum_eq_single p (fun i _ hi ↦ by simp [hi])
        (fun hm ↦ (hm (Finset.mem_univ p)).elim)]; simp
    rw [hstar, mul_comm, Complex.conj_mul', Complex.ofReal_pow]
  have hdsm : dotProduct (star v) (P.dynamicStiffness ω *ᵥ v) =
      -(((ω ^ 2 : ℝ) * ∑ i : Fin d, P.mass i * ‖v i‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * ((ω * ∑ ℓ : Fin (d + 1), P.damping ℓ * ‖linkExtension v ℓ‖ ^ 2 : ℝ) : ℂ) +
        ((∑ ℓ : Fin (d + 1), P.stiffness ℓ * ‖linkExtension v ℓ‖ ^ 2 : ℝ) : ℂ) := by
    rw [MassSpringChain.dynamicStiffness_def, Matrix.add_mulVec, Matrix.add_mulVec,
      dotProduct_add, dotProduct_add, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, MassSpringChain.dampingMatrix_def,
      MassSpringChain.stiffnessMatrix_def, star_dotProduct_massMatrix,
      star_dotProduct_chainTridiagonal, star_dotProduct_chainTridiagonal]; push_cast; ring
  have hcoef_im : ((((R.mass : ℂ) * (ω : ℂ) ^ 2 *
      (Complex.I * (ω : ℂ) * (R.damping : ℂ) + (R.stiffness : ℂ))) /
        passiveAbsorberDenom R ω)).im =
      -(R.mass ^ 2 * ω ^ 5 * R.damping) / Complex.normSq (passiveAbsorberDenom R ω) := by
    rw [Complex.div_im, passiveAbsorberDenom_def]
    simp only [sq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have him_zero := congrArg Complex.im hquad
  rw [passiveDSMActionReaction_def, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul, hdsm, hrank1] at him_zero
  simp only [Complex.sub_im, Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, hcoef_im, Complex.zero_im] at him_zero
  have hfact : ω * ((∑ ℓ : Fin (d + 1), P.damping ℓ * ‖linkExtension v ℓ‖ ^ 2) +
      (R.mass ^ 2 * ω ^ 4 * R.damping / Complex.normSq (passiveAbsorberDenom R ω)) *
        ‖v p‖ ^ 2) = 0 := by linear_combination him_zero
  have hterm2_nonneg : 0 ≤ (R.mass ^ 2 * ω ^ 4 * R.damping /
      Complex.normSq (passiveAbsorberDenom R ω)) * ‖v p‖ ^ 2 := by positivity
  have hboth := (mul_eq_zero.mp hfact).resolve_left hω
  have hsum_nonneg : 0 ≤ ∑ ℓ : Fin (d + 1), P.damping ℓ * ‖linkExtension v ℓ‖ ^ 2 :=
    Finset.univ.sum_nonneg fun ℓ _ ↦ mul_nonneg (hcP ℓ).le (sq_nonneg _)
  have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg
    (fun ℓ _ ↦ mul_nonneg (hcP ℓ).le (sq_nonneg _))).mp (by linarith)
  exact hv_ne (vec_eq_zero_of_linkExtension_eq_zero fun ℓ ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (hall_zero ℓ (Finset.mem_univ ℓ))).resolve_left (hcP ℓ).ne')))

/-- Equivalence between the passive steady-state chain-absorber phasor system and
`P(ω) x⃗ = f⃗_d B_d` together with the passive `x⃗_a` and `f⃗_a` transfer formulas. -/
theorem passive_phasor_balance_iff {d : ℕ} (P : MassSpringChain d) (R : DelayedResonator)
    (p : Fin d) {ω : ℝ} (hden : passiveAbsorberDenom R ω ≠ 0)
    (fdVec faVec xaVec : ℂ) (xVec : Fin d → ℂ) :
    (IsPhasorBalance P p ω fdVec faVec xVec ∧
      -((R.mass : ℂ) * (ω : ℂ) ^ 2) * xaVec =
        (Complex.I * (ω : ℂ) * (R.damping : ℂ) + (R.stiffness : ℂ)) * (xVec p - xaVec) ∧
      faVec = -((R.mass : ℂ) * (ω : ℂ) ^ 2) * xaVec) ↔
      (passiveDSM P R p ω *ᵥ xVec = fdVec • disturbanceInput ℂ d ∧
        xaVec = ((Complex.I * (ω : ℂ) * (R.damping : ℂ) + (R.stiffness : ℂ)) /
          passiveAbsorberDenom R ω) * xVec p ∧
        faVec = (-((R.mass : ℂ) * (ω : ℂ) ^ 2) *
          (Complex.I * (ω : ℂ) * (R.damping : ℂ) + (R.stiffness : ℂ)) /
            passiveAbsorberDenom R ω) * xVec p) := by
  rw [passive_absorber_phasor_iff R hden (xVec p) xaVec faVec]
  refine and_congr_left fun ⟨_, hfa⟩ ↦ ?_
  rw [isPhasorBalance_iff, passiveDSM_def, Matrix.add_mulVec, Matrix.smul_mulVec,
    vecMulVec_mulVec_comm, extendedBasis_dotProduct, smul_smul, hfa]
  set Z := Complex.I * (ω : ℂ) * (R.damping : ℂ) + (R.stiffness : ℂ)
  have hsmul : ((((R.mass : ℂ) * (ω : ℂ) ^ 2 * Z) / passiveAbsorberDenom R ω) * xVec p) •
      absorberInput ℂ p = -(((-((R.mass : ℂ) * (ω : ℂ) ^ 2) * Z / passiveAbsorberDenom R ω) *
        xVec p) • absorberInput ℂ p) := by rw [← neg_smul]; congr 1; ring
  rw [hsmul, ← sub_eq_add_neg, sub_eq_iff_eq_add, add_comm (fdVec • _)]

/-- Newtonian action-reaction passive steady-state equivalence (`-f⃗_a` on mass `m_p` and `+f⃗_a`
on absorber `m_a`), reducing to `passiveDSMActionReaction P R p ω *ᵥ xVec = f⃗_d B_d`. -/
theorem passive_actionReaction_phasor_balance_iff {d : ℕ} (P : MassSpringChain d)
    (R : DelayedResonator) (p : Fin d) {ω : ℝ} (hden : passiveAbsorberDenom R ω ≠ 0)
    (fdVec faVec xaVec : ℂ) (xVec : Fin d → ℂ) :
    (IsPhasorBalance P p ω fdVec (-faVec) xVec ∧
      -((R.mass : ℂ) * (ω : ℂ) ^ 2) * xaVec =
        (Complex.I * (ω : ℂ) * (R.damping : ℂ) + (R.stiffness : ℂ)) * (xVec p - xaVec) ∧
      faVec = -((R.mass : ℂ) * (ω : ℂ) ^ 2) * xaVec) ↔
      (passiveDSMActionReaction P R p ω *ᵥ xVec = fdVec • disturbanceInput ℂ d ∧
        xaVec = ((Complex.I * (ω : ℂ) * (R.damping : ℂ) + (R.stiffness : ℂ)) /
          passiveAbsorberDenom R ω) * xVec p ∧
        faVec = (-((R.mass : ℂ) * (ω : ℂ) ^ 2) *
          (Complex.I * (ω : ℂ) * (R.damping : ℂ) + (R.stiffness : ℂ)) /
            passiveAbsorberDenom R ω) * xVec p) := by
  rw [passive_absorber_phasor_iff R hden (xVec p) xaVec faVec]
  refine and_congr_left fun ⟨_, hfa⟩ ↦ ?_
  rw [isPhasorBalance_iff, passiveDSMActionReaction_def, Matrix.sub_mulVec, Matrix.smul_mulVec,
    vecMulVec_mulVec_comm, extendedBasis_dotProduct, smul_smul, hfa]
  set Z := Complex.I * (ω : ℂ) * (R.damping : ℂ) + (R.stiffness : ℂ)
  have hsmul : ((((R.mass : ℂ) * (ω : ℂ) ^ 2 * Z) / passiveAbsorberDenom R ω) * xVec p) •
      absorberInput ℂ p = (-(-((R.mass : ℂ) * (ω : ℂ) ^ 2) * Z / passiveAbsorberDenom R ω *
        xVec p)) • absorberInput ℂ p := by congr 1; ring
  rw [hsmul, sub_eq_iff_eq_add, add_comm (fdVec • _)]

/-- Physically positive `d = 1` counterexample at `ω = 1` where `passiveDSM` (retaining `+B_a f_a`
without Newton's `-B_a` reaction sign) vanishes identically and fails to be invertible. -/
theorem passiveDSM_not_isUnit_counterexample :
    let P : MassSpringChain 1 := ⟨![3], ![1 / 2, 1 / 2], ![1, 1]⟩
    let R : DelayedResonator := ⟨1, 1, 1⟩
    P.IsPhysicallyPositive ∧ R.IsPhysicallyPositive ∧ ¬ IsUnit (passiveDSM P R 0 1) := by
  intro P R
  refine ⟨(MassSpringChain.isPhysicallyPositive_iff P).mpr
      ⟨fun i ↦ by fin_cases i; norm_num [P], fun ℓ ↦ by fin_cases ℓ <;> norm_num [P],
        fun ℓ ↦ by fin_cases ℓ <;> norm_num [P]⟩,
    by rw [DelayedResonator.isPhysicallyPositive_iff]; norm_num [R], ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, Matrix.det_fin_one]
  simp only [P, R, passiveDSM_def, passiveAbsorberDenom_def, Matrix.add_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, MassSpringChain.dynamicStiffness_apply,
    MassSpringChain.dampingMatrix_apply, MassSpringChain.stiffnessMatrix_apply,
    chainTridiagonal_apply, absorberInput_apply, extendedBasis_apply, smul_eq_mul]
  have hden : ((1 : ℂ) - 1 * 1 ^ 2 + Complex.I * 1 * 1) = Complex.I := by ring
  norm_num [hden]
  linear_combination -Complex.I_sq

/-- Coordinate formula `x⃗_i^p = e_iᵀ P(ω)⁻¹ (f⃗_d B_d)` for passive chain displacements. -/
theorem passive_chain_displacement {d : ℕ} (P : MassSpringChain d) (R : DelayedResonator)
    (p i : Fin d) (ω : ℝ) (fdVec : ℂ) (xVec : Fin d → ℂ) (hUnit : IsUnit (passiveDSM P R p ω))
    (hBal : passiveDSM P R p ω *ᵥ xVec = fdVec • disturbanceInput ℂ d) :
    xVec i = dotProduct (extendedBasis ℂ d (i.val + 1))
      ((passiveDSM P R p ω)⁻¹ *ᵥ (fdVec • disturbanceInput ℂ d)) := by
  rw [← extendedBasis_dotProduct i xVec, ← hBal, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnit), Matrix.one_mulVec]

/-- Formula `x⃗_a^p = ((i ω c_a + k_a) / (k_a - m_a ω² + i ω c_a)) e_pᵀ P(ω)⁻¹ (f⃗_d B_d)` for the
passive absorber displacement phasor. -/
theorem passive_absorber_displacement {d : ℕ} (P : MassSpringChain d) (R : DelayedResonator)
    (p : Fin d) (ω : ℝ) (fdVec xaVec : ℂ) (xVec : Fin d → ℂ) (hUnit : IsUnit (passiveDSM P R p ω))
    (hBal : passiveDSM P R p ω *ᵥ xVec = fdVec • disturbanceInput ℂ d)
    (hxa : xaVec = ((Complex.I * (ω : ℂ) * (R.damping : ℂ) + (R.stiffness : ℂ)) /
      passiveAbsorberDenom R ω) * xVec p) :
    xaVec = ((Complex.I * (ω : ℂ) * (R.damping : ℂ) + (R.stiffness : ℂ)) /
      passiveAbsorberDenom R ω) * dotProduct (extendedBasis ℂ d (p.val + 1))
        ((passiveDSM P R p ω)⁻¹ *ᵥ (fdVec • disturbanceInput ℂ d)) := by
  rw [hxa, passive_chain_displacement P R p p ω fdVec xVec hUnit hBal]

/-- Maximal passive elastic potential energy `W_{ℓ,max}^p` in link `ℓ`. -/
theorem passive_linkEnergyMax_eq {d : ℕ} (P : MassSpringChain d) (R : DelayedResonator)
    (p : Fin d) (ℓ : Fin (d + 1)) (ω : ℝ) (fdVec : ℂ) (xVec : Fin d → ℂ)
    (hUnit : IsUnit (passiveDSM P R p ω))
    (hBal : passiveDSM P R p ω *ᵥ xVec = fdVec • disturbanceInput ℂ d) :
    linkEnergyMax P xVec ℓ = (1 / 2 : ℝ) * P.stiffness ℓ *
      ‖(dotProduct (extendedBasis ℂ d (ℓ.val + 1) - extendedBasis ℂ d ℓ.val)
        ((passiveDSM P R p ω)⁻¹ *ᵥ (fdVec • disturbanceInput ℂ d))) ^ 2‖ := by
  have hx : xVec = (passiveDSM P R p ω)⁻¹ *ᵥ (fdVec • disturbanceInput ℂ d) := by
    rw [← hBal, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnit), Matrix.one_mulVec]
  rw [linkEnergyMax_def, linkExtension_eq_extendedBasis_dotProduct, hx, norm_pow]

/-- Maximal passive elastic potential energy `W_{a,max}^p` in the absorber link. -/
theorem passive_absorberLinkEnergyMax_eq {d : ℕ} (P : MassSpringChain d) (R : DelayedResonator)
    (p : Fin d) (ω : ℝ) (fdVec xaVec : ℂ) (xVec : Fin d → ℂ) (hUnit : IsUnit (passiveDSM P R p ω))
    (hBal : passiveDSM P R p ω *ᵥ xVec = fdVec • disturbanceInput ℂ d)
    (hxa : xaVec = ((Complex.I * (ω : ℂ) * (R.damping : ℂ) + (R.stiffness : ℂ)) /
      passiveAbsorberDenom R ω) * xVec p) :
    absorberLinkEnergyMax R xaVec (xVec p) = (1 / 2 : ℝ) * R.stiffness *
      ‖(1 - (Complex.I * (ω : ℂ) * (R.damping : ℂ) + (R.stiffness : ℂ)) /
          passiveAbsorberDenom R ω) * dotProduct (extendedBasis ℂ d (p.val + 1))
            ((passiveDSM P R p ω)⁻¹ *ᵥ (fdVec • disturbanceInput ℂ d))‖ ^ 2 := by
  rw [absorberLinkEnergyMax_def, hxa, passive_chain_displacement P R p p ω fdVec xVec hUnit hBal]
  set Z := Complex.I * (ω : ℂ) * (R.damping : ℂ) + (R.stiffness : ℂ)
  set z := dotProduct (extendedBasis ℂ d (p.val + 1))
    ((passiveDSM P R p ω)⁻¹ *ᵥ (fdVec • disturbanceInput ℂ d))
  rw [show (Z / passiveAbsorberDenom R ω) * z - z =
    -((1 - Z / passiveAbsorberDenom R ω) * z) by ring, norm_neg]

/-- Decomposed subsystem entries `A_R`, `a_R`, `a_{s,s}`, `A_V`, `a_V`, `D_a`, and `D_d` for the
three-mass chain (`d = 3`, absorber at `0`, target mass `1`). -/
theorem threeMass_block_entries (P : MassSpringChain 3) (ω : ℝ) :
    let i0 : Fin (1 : Fin 3).val := ⟨0, by decide⟩
    let j0 : Fin (3 - 1 - (1 : Fin 3).val) := ⟨0, by decide⟩
    P.resonatingDSM 1 ω i0 i0 = -((P.mass 0 : ℂ) * (ω : ℂ) ^ 2) + (P.stiffness 0 : ℂ) +
        (P.stiffness 1 : ℂ) + Complex.I * (ω : ℂ) * ((P.damping 0 : ℂ) + (P.damping 1 : ℂ)) ∧
      P.resonatingCoupling 1 ω i0 =
        -(P.stiffness 1 : ℂ) - Complex.I * (ω : ℂ) * (P.damping 1 : ℂ) ∧
      P.targetDiagEntry 1 ω = -((P.mass 1 : ℂ) * (ω : ℂ) ^ 2) + (P.stiffness 1 : ℂ) +
        (P.stiffness 2 : ℂ) + Complex.I * (ω : ℂ) * ((P.damping 1 : ℂ) + (P.damping 2 : ℂ)) ∧
      P.vibratingDSM 1 ω j0 j0 = -((P.mass 2 : ℂ) * (ω : ℂ) ^ 2) + (P.stiffness 2 : ℂ) +
        (P.stiffness 3 : ℂ) + Complex.I * (ω : ℂ) * ((P.damping 2 : ℂ) + (P.damping 3 : ℂ)) ∧
      P.vibratingCoupling 1 ω j0 =
        -(P.stiffness 2 : ℂ) - Complex.I * (ω : ℂ) * (P.damping 2 : ℂ) ∧
      resonatingInput ℂ (0 : Fin 3) (1 : Fin 3) i0 = 1 ∧
      vibratingInput ℂ 3 (1 : Fin 3) j0 = 1 := by
  dsimp only; exact ⟨by simp; ring, by simp; ring, by simp; ring, by simp; ring, by simp; ring,
    by simp, by simp⟩

private theorem fin_one_dotProduct {n : ℕ} (hn : n = 1) (u v : Fin n → ℂ) (i : Fin n) :
    dotProduct u v = u i * v i := by subst hn; fin_cases i; simp [dotProduct]

private theorem fin_one_inv_mulVec {n : ℕ} (hn : n = 1) (M : Matrix (Fin n) (Fin n) ℂ)
    (u : Fin n → ℂ) (i : Fin n) : (M⁻¹ *ᵥ u) i = (M i i)⁻¹ * u i := by
  subst hn; fin_cases i; rw [Matrix.inv_def, Matrix.det_fin_one, Matrix.adjugate_fin_one,
    Ring.inverse_eq_inv, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]; rfl

private theorem threeMass_denoms_ne_zero {P : MassSpringChain 3} {ω : ℝ}
    (hP : P.IsPhysicallyPositive) (hω : ω ≠ 0) :
    (-((P.mass 0 : ℂ) * (ω : ℂ) ^ 2) + (P.stiffness 0 : ℂ) + (P.stiffness 1 : ℂ) +
        Complex.I * (ω : ℂ) * ((P.damping 0 : ℂ) + (P.damping 1 : ℂ))) ≠ 0 ∧
      (-((P.stiffness 1 : ℂ) + Complex.I * (ω : ℂ) * (P.damping 1 : ℂ))) ≠ 0 ∧
      (-((P.mass 2 : ℂ) * (ω : ℂ) ^ 2) + (P.stiffness 2 : ℂ) + (P.stiffness 3 : ℂ) +
        Complex.I * (ω : ℂ) * ((P.damping 2 : ℂ) + (P.damping 3 : ℂ))) ≠ 0 ∧
      (-((P.stiffness 2 : ℂ) + Complex.I * (ω : ℂ) * (P.damping 2 : ℂ))) ≠ 0 := by
  obtain ⟨_, hc, _⟩ := (MassSpringChain.isPhysicallyPositive_iff P).mp hP
  have hc0 := hc 0; have hc1 := hc 1; have hc2 := hc 2; have hc3 := hc 3
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · intro h; have him := congrArg Complex.im h
    simp only [sq, Complex.add_im, Complex.add_re, Complex.neg_im, Complex.ofReal_im,
      Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.zero_im] at him
    first
    | exact mul_ne_zero hω (by linarith : P.damping 0 + P.damping 1 ≠ 0) (by linarith)
    | exact mul_ne_zero hω hc1.ne' (by linarith)
    | exact mul_ne_zero hω (by linarith : P.damping 2 + P.damping 3 ≠ 0) (by linarith)
    | exact mul_ne_zero hω hc2.ne' (by linarith)

/-- Closed-form absorber link force phasor `f⃗_a` for stopping `m₂` in the three-mass chain. -/
theorem threeMass_stoppedAbsorberForce (P : MassSpringChain 3) {ω : ℝ} (fdVec : ℂ)
    (hP : P.IsPhysicallyPositive) (hω : ω ≠ 0) :
    stoppedAbsorberForce P 0 1 ω fdVec =
      -(((-((P.stiffness 2 : ℂ) + Complex.I * (ω : ℂ) * (P.damping 2 : ℂ))) *
        (-((P.mass 0 : ℂ) * (ω : ℂ) ^ 2) + (P.stiffness 0 : ℂ) + (P.stiffness 1 : ℂ) +
          Complex.I * (ω : ℂ) * ((P.damping 0 : ℂ) + (P.damping 1 : ℂ)))) /
        ((-((P.stiffness 1 : ℂ) + Complex.I * (ω : ℂ) * (P.damping 1 : ℂ))) *
          (-((P.mass 2 : ℂ) * (ω : ℂ) ^ 2) + (P.stiffness 2 : ℂ) + (P.stiffness 3 : ℂ) +
            Complex.I * (ω : ℂ) * ((P.damping 2 : ℂ) + (P.damping 3 : ℂ))))) * fdVec := by
  obtain ⟨hAR, haR, hAV, _⟩ := threeMass_denoms_ne_zero hP hω
  obtain ⟨eAR, eaR, _, eAV, eaV, eDa, eDd⟩ := threeMass_block_entries P ω
  let i0 : Fin (1 : Fin 3).val := ⟨0, by decide⟩
  let j0 : Fin (3 - 1 - (1 : Fin 3).val) := ⟨0, by decide⟩
  simp only [stoppedAbsorberForce_def, show (1 : Fin 3).val + 1 < 3 by decide, ↓reduceIte,
    stoppedAbsorberForceNormal_def, MassSpringChain.vibratingTransfer_def,
    MassSpringChain.resonatingTransfer_def]
  rw [fin_one_dotProduct rfl _ _ j0, fin_one_inv_mulVec rfl _ _ j0,
    fin_one_dotProduct rfl _ _ i0, fin_one_inv_mulVec rfl _ _ i0, eAR, eaR, eAV, eaV, eDa, eDd,
    show -(P.stiffness 1 : ℂ) - Complex.I * (ω : ℂ) * (P.damping 1 : ℂ) =
      -((P.stiffness 1 : ℂ) + Complex.I * (ω : ℂ) * (P.damping 1 : ℂ)) by ring,
    show -(P.stiffness 2 : ℂ) - Complex.I * (ω : ℂ) * (P.damping 2 : ℂ) =
      -((P.stiffness 2 : ℂ) + Complex.I * (ω : ℂ) * (P.damping 2 : ℂ)) by ring]
  field_simp [hAR, haR, hAV]

/-- Characterization of target-stage phasor balance (`xVec 1 = 0`) for the three-mass chain. -/
theorem threeMass_targetStage_iff (P : MassSpringChain 3) {ω : ℝ} (fdVec faVec : ℂ)
    (xVec : Fin 3 → ℂ) (hP : P.IsPhysicallyPositive) (hω : ω ≠ 0) :
    (IsPhasorBalance P 0 ω fdVec faVec xVec ∧ xVec 1 = 0) ↔
      (faVec = stoppedAbsorberForce P 0 1 ω fdVec ∧
        xVec 0 = -((-((P.stiffness 2 : ℂ) + Complex.I * (ω : ℂ) * (P.damping 2 : ℂ))) /
          ((-((P.stiffness 1 : ℂ) + Complex.I * (ω : ℂ) * (P.damping 1 : ℂ))) *
            (-((P.mass 2 : ℂ) * (ω : ℂ) ^ 2) + (P.stiffness 2 : ℂ) + (P.stiffness 3 : ℂ) +
              Complex.I * (ω : ℂ) * ((P.damping 2 : ℂ) + (P.damping 3 : ℂ))))) * fdVec ∧
        xVec 1 = 0 ∧
        xVec 2 = (1 / (-((P.mass 2 : ℂ) * (ω : ℂ) ^ 2) + (P.stiffness 2 : ℂ) +
          (P.stiffness 3 : ℂ) + Complex.I * (ω : ℂ) *
            ((P.damping 2 : ℂ) + (P.damping 3 : ℂ)))) * fdVec) := by
  obtain ⟨_, haR, hAV, _⟩ := threeMass_denoms_ne_zero hP hω
  rw [isPhasorBalance_iff, threeMass_stoppedAbsorberForce P fdVec hP hω]
  set AR : ℂ := -((P.mass 0 : ℂ) * (ω : ℂ) ^ 2) + (P.stiffness 0 : ℂ) + (P.stiffness 1 : ℂ) +
    Complex.I * (ω : ℂ) * ((P.damping 0 : ℂ) + (P.damping 1 : ℂ))
  set aR : ℂ := -((P.stiffness 1 : ℂ) + Complex.I * (ω : ℂ) * (P.damping 1 : ℂ))
  set AV : ℂ := -((P.mass 2 : ℂ) * (ω : ℂ) ^ 2) + (P.stiffness 2 : ℂ) + (P.stiffness 3 : ℂ) +
    Complex.I * (ω : ℂ) * ((P.damping 2 : ℂ) + (P.damping 3 : ℂ))
  set aV : ℂ := -((P.stiffness 2 : ℂ) + Complex.I * (ω : ℂ) * (P.damping 2 : ℂ))
  have hiff3 : ∀ (f g : Fin 3 → ℂ), f = g ↔ (f 0 = g 0 ∧ f 1 = g 1 ∧ f 2 = g 2) :=
    fun f g ↦ ⟨fun h ↦ by simp [h], fun ⟨h0, h1, h2⟩ ↦ by ext i; fin_cases i <;> assumption⟩
  have hrows : ∀ (y : Fin 3 → ℂ), y 1 = 0 →
      (P.dynamicStiffness ω *ᵥ y = fdVec • disturbanceInput ℂ 3 + faVec • absorberInput ℂ 0 ↔
        AR * y 0 = faVec ∧ aR * y 0 + aV * y 2 = 0 ∧ AV * y 2 = fdVec) := by
    intro y hy1; rw [hiff3]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue, hy1, mul_zero,
      add_zero, MassSpringChain.dynamicStiffness_apply, MassSpringChain.dampingMatrix_apply,
      MassSpringChain.stiffnessMatrix_apply, chainTridiagonal_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, disturbanceInput_apply, absorberInput_apply]; norm_num
    exact and_congr (by dsimp [AR]; constructor <;> intro h <;> linear_combination h)
      (and_congr (by dsimp [aR, aV]; constructor <;> intro h <;> linear_combination h)
        (by dsimp [AV]; constructor <;> intro h <;> linear_combination h))
  refine ⟨fun ⟨hBal, hx1⟩ ↦ ?_, fun ⟨hfa, hx0, hx1, hx2⟩ ↦ ?_⟩
  · obtain ⟨e0, e1, e2⟩ := (hrows xVec hx1).mp hBal
    have hx2 : xVec 2 = (1 / AV) * fdVec := by rw [← e2]; field_simp [hAV]
    have hx0 : xVec 0 = -(aV / (aR * AV)) * fdVec := by
      apply mul_left_cancel₀ haR
      rw [show aR * xVec 0 = -(aV * ((1 / AV) * fdVec)) by rw [← hx2]; linear_combination e1]
      field_simp [haR, hAV]
    exact ⟨by rw [← e0, hx0]; ring, hx0, hx1, hx2⟩
  · refine ⟨(hrows xVec hx1).mpr ⟨by rw [hx0, hfa]; ring, ?_, by rw [hx2]; field_simp [hAV]⟩, hx1⟩
    rw [hx0, hx2]; field_simp [haR, hAV]; ring

/-- Repaired displacement phasor `x⃗₁` (`xVec 0`) at the target stage (`xVec 1 = 0`). -/
theorem threeMass_targetStage_x1 (P : MassSpringChain 3) {ω : ℝ} (fdVec faVec : ℂ)
    (xVec : Fin 3 → ℂ) (hP : P.IsPhysicallyPositive) (hω : ω ≠ 0)
    (hBal : IsPhasorBalance P 0 ω fdVec faVec xVec) (hx1 : xVec 1 = 0) :
    xVec 0 = -((-((P.stiffness 2 : ℂ) + Complex.I * (ω : ℂ) * (P.damping 2 : ℂ))) /
      ((-((P.stiffness 1 : ℂ) + Complex.I * (ω : ℂ) * (P.damping 1 : ℂ))) *
        (-((P.mass 2 : ℂ) * (ω : ℂ) ^ 2) + (P.stiffness 2 : ℂ) + (P.stiffness 3 : ℂ) +
          Complex.I * (ω : ℂ) * ((P.damping 2 : ℂ) + (P.damping 3 : ℂ))))) * fdVec :=
  ((threeMass_targetStage_iff P fdVec faVec xVec hP hω).mp ⟨hBal, hx1⟩).2.1

/-- Repaired displacement phasor `x⃗₃` (`xVec 2`) at the target stage (`xVec 1 = 0`). -/
theorem threeMass_targetStage_x3 (P : MassSpringChain 3) {ω : ℝ} (fdVec faVec : ℂ)
    (xVec : Fin 3 → ℂ) (hP : P.IsPhysicallyPositive) (hω : ω ≠ 0)
    (hBal : IsPhasorBalance P 0 ω fdVec faVec xVec) (hx1 : xVec 1 = 0) :
    xVec 2 = (1 / (-((P.mass 2 : ℂ) * (ω : ℂ) ^ 2) + (P.stiffness 2 : ℂ) + (P.stiffness 3 : ℂ) +
      Complex.I * (ω : ℂ) * ((P.damping 2 : ℂ) + (P.damping 3 : ℂ)))) * fdVec :=
  ((threeMass_targetStage_iff P fdVec faVec xVec hP hω).mp ⟨hBal, hx1⟩).2.2.2

private theorem norm_sq_k_add_I_c (k c ω : ℝ) :
    ‖(k : ℂ) + Complex.I * (ω : ℂ) * (c : ℂ)‖ ^ 2 = k ^ 2 + c ^ 2 * ω ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring

private theorem norm_sq_vibrating_denom (m k3 k4 c3 c4 ω : ℝ) :
    ‖-((m : ℂ) * (ω : ℂ) ^ 2) + (k3 : ℂ) + (k4 : ℂ) +
      Complex.I * (ω : ℂ) * ((c3 : ℂ) + (c4 : ℂ))‖ ^ 2 =
      (-m * ω ^ 2 + k3 + k4) ^ 2 + (c3 + c4) ^ 2 * ω ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]; ring

/-- Closed-form maximal elastic energy `W_{1,max}` in link `0` at the target stage. -/
theorem threeMass_linkEnergyMax_zero (P : MassSpringChain 3) {ω : ℝ} (fdVec faVec : ℂ)
    (xVec : Fin 3 → ℂ) (hP : P.IsPhysicallyPositive) (hω : ω ≠ 0)
    (hBal : IsPhasorBalance P 0 ω fdVec faVec xVec) (hx1 : xVec 1 = 0) :
    linkEnergyMax P xVec 0 = (1 / 2 : ℝ) * P.stiffness 0 *
      ((P.stiffness 2 ^ 2 + P.damping 2 ^ 2 * ω ^ 2) /
        ((P.stiffness 1 ^ 2 + P.damping 1 ^ 2 * ω ^ 2) *
          ((-P.mass 2 * ω ^ 2 + P.stiffness 2 + P.stiffness 3) ^ 2 +
            (P.damping 2 + P.damping 3) ^ 2 * ω ^ 2))) * ‖fdVec‖ ^ 2 := by
  rw [linkEnergyMax_def, linkExtension_def]
  change (1 / 2 : ℝ) * P.stiffness 0 * ‖xVec 0 - 0‖ ^ 2 = _
  rw [sub_zero, threeMass_targetStage_x1 P fdVec faVec xVec hP hω hBal hx1]
  simp only [norm_mul, norm_neg, norm_div, mul_pow, div_pow, norm_sq_k_add_I_c,
    norm_sq_vibrating_denom]; ring

/-- Closed-form maximal elastic energy `W_{2,max}` in link `1` at the target stage. -/
theorem threeMass_linkEnergyMax_one (P : MassSpringChain 3) {ω : ℝ} (fdVec faVec : ℂ)
    (xVec : Fin 3 → ℂ) (hP : P.IsPhysicallyPositive) (hω : ω ≠ 0)
    (hBal : IsPhasorBalance P 0 ω fdVec faVec xVec) (hx1 : xVec 1 = 0) :
    linkEnergyMax P xVec 1 = (1 / 2 : ℝ) * P.stiffness 1 *
      ((P.stiffness 2 ^ 2 + P.damping 2 ^ 2 * ω ^ 2) /
        ((P.stiffness 1 ^ 2 + P.damping 1 ^ 2 * ω ^ 2) *
          ((-P.mass 2 * ω ^ 2 + P.stiffness 2 + P.stiffness 3) ^ 2 +
            (P.damping 2 + P.damping 3) ^ 2 * ω ^ 2))) * ‖fdVec‖ ^ 2 := by
  rw [linkEnergyMax_def, linkExtension_def]
  change (1 / 2 : ℝ) * P.stiffness 1 * ‖xVec 1 - xVec 0‖ ^ 2 = _
  rw [hx1, zero_sub, norm_neg, threeMass_targetStage_x1 P fdVec faVec xVec hP hω hBal hx1]
  simp only [norm_mul, norm_neg, norm_div, mul_pow, div_pow, norm_sq_k_add_I_c,
    norm_sq_vibrating_denom]; ring

/-- Closed-form maximal elastic energy `W_{3,max}` in link `2` at the target stage. -/
theorem threeMass_linkEnergyMax_two (P : MassSpringChain 3) {ω : ℝ} (fdVec faVec : ℂ)
    (xVec : Fin 3 → ℂ) (hP : P.IsPhysicallyPositive) (hω : ω ≠ 0)
    (hBal : IsPhasorBalance P 0 ω fdVec faVec xVec) (hx1 : xVec 1 = 0) :
    linkEnergyMax P xVec 2 = (1 / 2 : ℝ) * P.stiffness 2 *
      (1 / ((-P.mass 2 * ω ^ 2 + P.stiffness 2 + P.stiffness 3) ^ 2 +
        (P.damping 2 + P.damping 3) ^ 2 * ω ^ 2)) * ‖fdVec‖ ^ 2 := by
  rw [linkEnergyMax_def, linkExtension_def]
  change (1 / 2 : ℝ) * P.stiffness 2 * ‖xVec 2 - xVec 1‖ ^ 2 = _
  rw [hx1, sub_zero, threeMass_targetStage_x3 P fdVec faVec xVec hP hω hBal hx1]
  simp only [norm_mul, norm_div, norm_one, mul_pow, div_pow, one_pow]
  rw [norm_sq_vibrating_denom]; ring

/-- Closed-form maximal elastic energy `W_{4,max}` in link `3` at the target stage. -/
theorem threeMass_linkEnergyMax_three (P : MassSpringChain 3) {ω : ℝ} (fdVec faVec : ℂ)
    (xVec : Fin 3 → ℂ) (hP : P.IsPhysicallyPositive) (hω : ω ≠ 0)
    (hBal : IsPhasorBalance P 0 ω fdVec faVec xVec) (hx1 : xVec 1 = 0) :
    linkEnergyMax P xVec 3 = (1 / 2 : ℝ) * P.stiffness 3 *
      (1 / ((-P.mass 2 * ω ^ 2 + P.stiffness 2 + P.stiffness 3) ^ 2 +
        (P.damping 2 + P.damping 3) ^ 2 * ω ^ 2)) * ‖fdVec‖ ^ 2 := by
  rw [linkEnergyMax_def, linkExtension_def]
  change (1 / 2 : ℝ) * P.stiffness 3 * ‖(0 : ℂ) - xVec 2‖ ^ 2 = _
  rw [zero_sub, norm_neg, threeMass_targetStage_x3 P fdVec faVec xVec hP hω hBal hx1]
  simp only [norm_mul, norm_div, norm_one, mul_pow, div_pow, one_pow]
  rw [norm_sq_vibrating_denom]; ring

/-- Coupled target-stage phasor conditions for the three-mass chain (`p = 0`, `s = 1`) and `R`. -/
def IsThreeMassTargetStage (P : MassSpringChain 3) (R : DelayedResonator) (ω : ℝ)
    (fdVec faVec xaVec uVec : ℂ) (xVec : Fin 3 → ℂ) : Prop :=
  IsPhasorBalance P 0 ω fdVec faVec xVec ∧ xVec 1 = 0 ∧
    -((R.mass : ℂ) * (ω : ℂ) ^ 2) * xaVec = faVec ∧ -((R.mass : ℂ) * (ω : ℂ) ^ 2) * xaVec =
      (Complex.I * (ω : ℂ) * (R.damping : ℂ) + (R.stiffness : ℂ)) * (xVec 0 - xaVec) + uVec

/-- Unfolding equivalence for `IsThreeMassTargetStage`. -/
@[simp]
theorem isThreeMassTargetStage_iff (P : MassSpringChain 3) (R : DelayedResonator) (ω : ℝ)
    (fdVec faVec xaVec uVec : ℂ) (xVec : Fin 3 → ℂ) :
    IsThreeMassTargetStage P R ω fdVec faVec xaVec uVec xVec ↔
      IsPhasorBalance P 0 ω fdVec faVec xVec ∧ xVec 1 = 0 ∧
        -((R.mass : ℂ) * (ω : ℂ) ^ 2) * xaVec = faVec ∧ -((R.mass : ℂ) * (ω : ℂ) ^ 2) * xaVec =
          (Complex.I * (ω : ℂ) * (R.damping : ℂ) + (R.stiffness : ℂ)) * (xVec 0 - xaVec) +
            uVec := Iff.rfl

/-- Independence of `W_{1,max}, ..., W_{4,max}` from `m₁`, `m₂`, and `m_a` at the target stage. -/
theorem threeMass_linkEnergyMax_indep_m1_m2_ma {P₁ P₂ : MassSpringChain 3}
    {R₁ R₂ : DelayedResonator} {ω : ℝ} {fdVec fa₁ fa₂ xa₁ xa₂ u₁ u₂ : ℂ} {x₁ x₂ : Fin 3 → ℂ}
    (hP₁ : P₁.IsPhysicallyPositive) (hP₂ : P₂.IsPhysicallyPositive) (hω : ω ≠ 0)
    (hm3 : P₁.mass 2 = P₂.mass 2) (hk : P₁.stiffness = P₂.stiffness)
    (hc : P₁.damping = P₂.damping)
    (hS₁ : IsThreeMassTargetStage P₁ R₁ ω fdVec fa₁ xa₁ u₁ x₁)
    (hS₂ : IsThreeMassTargetStage P₂ R₂ ω fdVec fa₂ xa₂ u₂ x₂) (ℓ : Fin 4) :
    linkEnergyMax P₁ x₁ ℓ = linkEnergyMax P₂ x₂ ℓ := by
  obtain ⟨hBal₁, hx1₁, _, _⟩ := (isThreeMassTargetStage_iff P₁ R₁ ω fdVec fa₁ xa₁ u₁ x₁).mp hS₁
  obtain ⟨hBal₂, hx1₂, _, _⟩ := (isThreeMassTargetStage_iff P₂ R₂ ω fdVec fa₂ xa₂ u₂ x₂).mp hS₂
  fin_cases ℓ
  · change linkEnergyMax P₁ x₁ 0 = linkEnergyMax P₂ x₂ 0
    rw [threeMass_linkEnergyMax_zero P₁ fdVec fa₁ x₁ hP₁ hω hBal₁ hx1₁,
      threeMass_linkEnergyMax_zero P₂ fdVec fa₂ x₂ hP₂ hω hBal₂ hx1₂, hm3, hk, hc]
  · change linkEnergyMax P₁ x₁ 1 = linkEnergyMax P₂ x₂ 1
    rw [threeMass_linkEnergyMax_one P₁ fdVec fa₁ x₁ hP₁ hω hBal₁ hx1₁,
      threeMass_linkEnergyMax_one P₂ fdVec fa₂ x₂ hP₂ hω hBal₂ hx1₂, hm3, hk, hc]
  · change linkEnergyMax P₁ x₁ 2 = linkEnergyMax P₂ x₂ 2
    rw [threeMass_linkEnergyMax_two P₁ fdVec fa₁ x₁ hP₁ hω hBal₁ hx1₁,
      threeMass_linkEnergyMax_two P₂ fdVec fa₂ x₂ hP₂ hω hBal₂ hx1₂, hm3, hk, hc]
  · change linkEnergyMax P₁ x₁ 3 = linkEnergyMax P₂ x₂ 3
    rw [threeMass_linkEnergyMax_three P₁ fdVec fa₁ x₁ hP₁ hω hBal₁ hx1₁,
      threeMass_linkEnergyMax_three P₂ fdVec fa₂ x₂ hP₂ hω hBal₂ hx1₂, hm3, hk, hc]

/-- Closed-form absorber displacement phasor `x⃗_a` at the target stage of the three-mass chain. -/
theorem threeMass_absorber_displacement (P : MassSpringChain 3) (R : DelayedResonator) {ω : ℝ}
    {fdVec faVec xaVec uVec : ℂ} {xVec : Fin 3 → ℂ}
    (hP : P.IsPhysicallyPositive) (hm : R.mass ≠ 0) (hω : ω ≠ 0)
    (hS : IsThreeMassTargetStage P R ω fdVec faVec xaVec uVec xVec) :
    xaVec = (((-((P.stiffness 2 : ℂ) + Complex.I * (ω : ℂ) * (P.damping 2 : ℂ))) *
      (-((P.mass 0 : ℂ) * (ω : ℂ) ^ 2) + (P.stiffness 0 : ℂ) + (P.stiffness 1 : ℂ) +
        Complex.I * (ω : ℂ) * ((P.damping 0 : ℂ) + (P.damping 1 : ℂ)))) /
      (((R.mass : ℂ) * (ω : ℂ) ^ 2) *
        (-((P.stiffness 1 : ℂ) + Complex.I * (ω : ℂ) * (P.damping 1 : ℂ))) *
        (-((P.mass 2 : ℂ) * (ω : ℂ) ^ 2) + (P.stiffness 2 : ℂ) + (P.stiffness 3 : ℂ) +
          Complex.I * (ω : ℂ) * ((P.damping 2 : ℂ) + (P.damping 3 : ℂ))))) * fdVec := by
  obtain ⟨hBal, hx1, hxa, _⟩ := (isThreeMassTargetStage_iff _ _ _ _ _ _ _ _).mp hS
  have hfa := ((threeMass_targetStage_iff P fdVec faVec xVec hP hω).mp ⟨hBal, hx1⟩).1
  rw [threeMass_stoppedAbsorberForce P fdVec hP hω] at hfa
  have hmc : (R.mass : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  obtain ⟨_, haR, hAV, _⟩ := threeMass_denoms_ne_zero hP hω
  apply mul_left_cancel₀ (mul_ne_zero hmc (pow_ne_zero 2 hωc))
  rw [show ((R.mass : ℂ) * (ω : ℂ) ^ 2) * xaVec = -faVec by linear_combination -hxa, hfa]
  field_simp [hmc, hωc, haR, hAV]

/-- Repaired active control force phasor `u⃗ = -m_a ω² x⃗_a - (i ω c_a + k_a)(x⃗₁ - x⃗_a)`. -/
theorem threeMass_control_phasor (P : MassSpringChain 3) (R : DelayedResonator) (ω : ℝ)
    {fdVec faVec xaVec uVec : ℂ} {xVec : Fin 3 → ℂ}
    (hS : IsThreeMassTargetStage P R ω fdVec faVec xaVec uVec xVec) :
    uVec = -((R.mass : ℂ) * (ω : ℂ) ^ 2) * xaVec -
      (Complex.I * (ω : ℂ) * (R.damping : ℂ) + (R.stiffness : ℂ)) * (xVec 0 - xaVec) := by
  obtain ⟨_, _, _, hu⟩ := (isThreeMassTargetStage_iff _ _ _ _ _ _ _ _).mp hS
  linear_combination -hu

/-- Nominal three-mass experimental chain parameters:
`m = [1.49, 0.509, 1.11]`, `c = [4.35, 0.85, 1.85, 4.95]`, `k = [1001, 749, 711, 950]`. -/
noncomputable def sec4NominalChain : MassSpringChain 3 where
  mass := ![149 / 100, 509 / 1000, 111 / 100]
  damping := ![435 / 100, 85 / 100, 185 / 100, 495 / 100]
  stiffness := ![1001, 749, 711, 950]

/-- Nominal delayed resonator parameters: `m_a = 0.42`, `c_a = 1.8`, `k_a = 407`. -/
noncomputable def sec4NominalResonator : DelayedResonator where
  mass := 42 / 100; damping := 18 / 10; stiffness := 407

/-- Nominal excitation frequency `ω = 26.389 s⁻¹` for the three-mass experimental setup. -/
noncomputable def sec4NominalOmega : ℝ := 26389 / 1000

/-- Nominal disturbance force phasor `f⃗_d = 2 N` for the three-mass experimental setup. -/
def sec4NominalDisturbance : ℂ := 2

theorem sec4NominalChain_def :
    sec4NominalChain =
      { mass := ![149 / 100, 509 / 1000, 111 / 100]
        damping := ![435 / 100, 85 / 100, 185 / 100, 495 / 100]
        stiffness := ![1001, 749, 711, 950] } := by rfl

theorem sec4NominalOmega_def : sec4NominalOmega = 26389 / 1000 := by rfl

theorem sec4NominalDisturbance_def : sec4NominalDisturbance = 2 := by rfl

/-- Strict physical positivity of `sec4NominalChain`. -/
theorem sec4NominalChain_isPhysicallyPositive : sec4NominalChain.IsPhysicallyPositive := by
  rw [MassSpringChain.isPhysicallyPositive_iff]
  exact ⟨fun i ↦ by fin_cases i <;> norm_num [sec4NominalChain],
    fun ℓ ↦ by fin_cases ℓ <;> norm_num [sec4NominalChain],
    fun ℓ ↦ by fin_cases ℓ <;> norm_num [sec4NominalChain]⟩

/-- Strict physical positivity of `sec4NominalResonator`. -/
theorem sec4NominalResonator_isPhysicallyPositive :
    sec4NominalResonator.IsPhysicallyPositive := by
  rw [DelayedResonator.isPhysicallyPositive_iff]; norm_num [sec4NominalResonator]

private theorem sec4NominalOmega_pos : 0 < sec4NominalOmega := by norm_num [sec4NominalOmega]

/-- Target-stage solution on `sec4NominalChain` and refutation of the unsigned `x⃗₁` fraction
in `main_revised.tex` line 883, Eq. (82). -/
theorem sec4_errata_eq82_x1_counterexample :
    let P := sec4NominalChain; let ω := sec4NominalOmega; let fdVec := sec4NominalDisturbance
    (∃ faVec : ℂ, ∃ xVec : Fin 3 → ℂ, IsPhasorBalance P 0 ω fdVec faVec xVec ∧ xVec 1 = 0) ∧
      ∀ (faVec : ℂ) (xVec : Fin 3 → ℂ), IsPhasorBalance P 0 ω fdVec faVec xVec → xVec 1 = 0 →
        xVec 0 ≠ ((-((P.stiffness 2 : ℂ) + Complex.I * (ω : ℂ) * (P.damping 2 : ℂ))) /
          ((-((P.stiffness 1 : ℂ) + Complex.I * (ω : ℂ) * (P.damping 1 : ℂ))) *
            (-((P.mass 2 : ℂ) * (ω : ℂ) ^ 2) + (P.stiffness 2 : ℂ) + (P.stiffness 3 : ℂ) +
              Complex.I * (ω : ℂ) * ((P.damping 2 : ℂ) + (P.damping 3 : ℂ))))) * fdVec := by
  dsimp only; set P := sec4NominalChain; set ω := sec4NominalOmega
  set fdVec := sec4NominalDisturbance; have hP := sec4NominalChain_isPhysicallyPositive
  have hω : ω ≠ 0 := sec4NominalOmega_pos.ne'
  obtain ⟨_, haR, hAV, haV⟩ := threeMass_denoms_ne_zero hP hω
  set AV : ℂ := -((P.mass 2 : ℂ) * (ω : ℂ) ^ 2) + (P.stiffness 2 : ℂ) + (P.stiffness 3 : ℂ) +
    Complex.I * (ω : ℂ) * ((P.damping 2 : ℂ) + (P.damping 3 : ℂ))
  set X0p : ℂ := ((-((P.stiffness 2 : ℂ) + Complex.I * (ω : ℂ) * (P.damping 2 : ℂ))) /
    ((-((P.stiffness 1 : ℂ) + Complex.I * (ω : ℂ) * (P.damping 1 : ℂ))) * AV)) * fdVec
  refine ⟨⟨stoppedAbsorberForce P 0 1 ω fdVec, ![-X0p, 0, (1 / AV) * fdVec], ?_⟩, ?_⟩
  · rw [threeMass_targetStage_iff P fdVec _ _ hP hω]; exact ⟨rfl, by simp [X0p, AV], rfl, rfl⟩
  · intro faVec xVec hBal hx1 heq
    have hx0 : xVec 0 = -X0p := by
      rw [threeMass_targetStage_x1 P fdVec faVec xVec hP hω hBal hx1]; dsimp [X0p, AV]; ring
    have hfd : fdVec ≠ 0 := by norm_num [fdVec, sec4NominalDisturbance]
    exact mul_ne_zero (div_ne_zero haV (mul_ne_zero haR hAV)) hfd
      (by linear_combination -(hx0.symm.trans heq) / 2)

/-- Refutation of the negated fraction for `x⃗₃` (`xVec 2`) on the physically positive nominal
three-mass setup (`main_revised.tex` line 884, Eq. (83)). -/
theorem sec4_errata_eq83_x3_counterexample :
    let P := sec4NominalChain; let ω := sec4NominalOmega; let fdVec := sec4NominalDisturbance
    (∃ faVec : ℂ, ∃ xVec : Fin 3 → ℂ, IsPhasorBalance P 0 ω fdVec faVec xVec ∧ xVec 1 = 0) ∧
      ∀ (faVec : ℂ) (xVec : Fin 3 → ℂ), IsPhasorBalance P 0 ω fdVec faVec xVec → xVec 1 = 0 →
        xVec 2 ≠ -(1 / (-((P.mass 2 : ℂ) * (ω : ℂ) ^ 2) + (P.stiffness 2 : ℂ) +
          (P.stiffness 3 : ℂ) + Complex.I * (ω : ℂ) *
            ((P.damping 2 : ℂ) + (P.damping 3 : ℂ)))) * fdVec := by
  dsimp only; set P := sec4NominalChain; set ω := sec4NominalOmega
  set fdVec := sec4NominalDisturbance; have hP := sec4NominalChain_isPhysicallyPositive
  have hω : ω ≠ 0 := sec4NominalOmega_pos.ne'
  obtain ⟨_, _, hAV, _⟩ := threeMass_denoms_ne_zero hP hω
  refine ⟨sec4_errata_eq82_x1_counterexample.1, fun faVec xVec hBal hx1 heq ↦ ?_⟩
  have hx2 := threeMass_targetStage_x3 P fdVec faVec xVec hP hω hBal hx1
  have hfd : fdVec ≠ 0 := by norm_num [fdVec, sec4NominalDisturbance]
  exact mul_ne_zero (one_div_ne_zero hAV) hfd (by linear_combination (hx2.symm.trans heq) / 2)

/-- Existence of a coupled target-stage steady-state solution on the physically positive nominal
three-mass setup, and refutation of `-m_a ω² - (i ω c_a + k_a)(x⃗₁ - x⃗_a)` omitting `* x⃗_a`
(`main_revised.tex` line 905, Eq. (89)). -/
theorem sec4_errata_eq89_control_counterexample :
    let P := sec4NominalChain; let R := sec4NominalResonator
    let ω := sec4NominalOmega; let fdVec := sec4NominalDisturbance
    (∃ (faVec xaVec uVec : ℂ) (xVec : Fin 3 → ℂ),
      IsThreeMassTargetStage P R ω fdVec faVec xaVec uVec xVec) ∧
      ∀ (faVec xaVec uVec : ℂ) (xVec : Fin 3 → ℂ),
        IsThreeMassTargetStage P R ω fdVec faVec xaVec uVec xVec →
          uVec ≠ -((R.mass : ℂ) * (ω : ℂ) ^ 2) -
            (Complex.I * (ω : ℂ) * (R.damping : ℂ) + (R.stiffness : ℂ)) * (xVec 0 - xaVec) := by
  dsimp only; set P := sec4NominalChain; set R := sec4NominalResonator
  set ω := sec4NominalOmega; set fdVec := sec4NominalDisturbance
  have hP := sec4NominalChain_isPhysicallyPositive
  have hR := sec4NominalResonator_isPhysicallyPositive
  have hm : R.mass ≠ 0 := ((DelayedResonator.isPhysicallyPositive_iff R).mp hR).1.ne'
  have hω : ω ≠ 0 := sec4NominalOmega_pos.ne'
  have hmc : (R.mass : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  obtain ⟨fa0, x0, hBal0, hx10⟩ := sec4_errata_eq82_x1_counterexample.1
  let xa0 := -(1 / ((R.mass : ℂ) * (ω : ℂ) ^ 2)) * fa0
  refine ⟨⟨fa0, xa0, -((R.mass : ℂ) * (ω : ℂ) ^ 2) * xa0 -
    (Complex.I * (ω : ℂ) * (R.damping : ℂ) + (R.stiffness : ℂ)) * (x0 0 - xa0), x0, ?_⟩, ?_⟩
  · rw [isThreeMassTargetStage_iff]
    exact ⟨hBal0, hx10, by dsimp [xa0]; field_simp [hmc, hωc], by ring⟩
  · intro faVec xaVec uVec xVec hS heq
    have hu := threeMass_control_phasor P R ω hS
    have hxa_eq_one : xaVec = 1 := sub_eq_zero.mp
      ((mul_eq_zero.mp (show ((R.mass : ℂ) * (ω : ℂ) ^ 2) * (xaVec - 1) = 0 by
        linear_combination -(hu.symm.trans heq))).resolve_left
          (mul_ne_zero hmc (pow_ne_zero 2 hωc)))
    have hxa_form := threeMass_absorber_displacement P R hP hm hω hS
    rw [hxa_eq_one, div_mul_eq_mul_div] at hxa_form
    obtain ⟨_, haR, hAV, _⟩ := threeMass_denoms_ne_zero hP hω
    have hden : ((R.mass : ℂ) * (ω : ℂ) ^ 2) *
        (-((P.stiffness 1 : ℂ) + Complex.I * (ω : ℂ) * (P.damping 1 : ℂ))) *
        (-((P.mass 2 : ℂ) * (ω : ℂ) ^ 2) + (P.stiffness 2 : ℂ) + (P.stiffness 3 : ℂ) +
          Complex.I * (ω : ℂ) * ((P.damping 2 : ℂ) + (P.damping 3 : ℂ))) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hmc (pow_ne_zero 2 hωc)) haR) hAV
    have hre := congrArg Complex.re ((eq_div_iff hden).mp hxa_form)
    simp only [P, R, ω, fdVec, sec4NominalChain, sec4NominalResonator, sec4NominalOmega,
      sec4NominalDisturbance, sq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, one_mul] at hre
    norm_num at hre

/-- Physically positive `d = 4` (`p = 0, s = 1`, `ω = 1`) counterexample refuting Proposition 2's
literal vibrating-subsystem unit vector `e_{v,j} = [o_{s-j-1}ᵀ, 1, o_{d-j}ᵀ]ᵀ` and boundary zero
dimension `d - s - 1` (`main_revised.tex` line 450, Eq. (36)): signed leading block
`(s - j - 1) : ℤ` is negative for `j ≥ s + 1`, its `ℕ`-truncated version places `1` at
coordinate `0` (`j = 2` vs `j = 3`) so Eq. (36) fails on link `4` (`ℓ = 3`), and
`d - s - 1 ≠ d - s`. -/
theorem vibratingExtendedBasis_errata_counterexample :
    let P : MassSpringChain 4 := ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1⟩
    let s : Fin 4 := ⟨1, by decide⟩
    let litVec : ℕ → Fin (4 - 1 - s.val) → ℂ := fun m k ↦
      if k.val = (s.val + 1) - m - 1 then 1 else 0
    P.IsPhysicallyPositive ∧ (1 : ℤ) + 1 - 3 - 1 < 0 ∧ (4 - 2 - 1 : ℕ) ≠ 4 - 2 ∧
      ∃ (faVec : ℂ) (xVec : Fin 4 → ℂ), IsPhasorBalance P 0 1 (1 : ℂ) faVec xVec ∧ xVec s = 0 ∧
        linkEnergyMax P xVec 3 ≠ (1 / 2 : ℝ) * P.stiffness 3 *
          ‖dotProduct (litVec 4 - litVec 3)
            ((P.vibratingDSM s 1)⁻¹ *ᵥ ((1 : ℂ) • vibratingInput ℂ 4 s))‖ ^ 2 := by
  intro P s litVec
  have hP : P.IsPhysicallyPositive := by
    rw [MassSpringChain.isPhysicallyPositive_iff]
    exact ⟨fun _ ↦ by norm_num [P], fun _ ↦ by norm_num [P], fun _ ↦ by norm_num [P]⟩
  have hV := vibratingDSM_isUnit_of_pos_damping P s one_ne_zero fun _ ↦ by norm_num [P]
  have hRunit := resonatingDSM_isUnit_of_pos_damping P s one_ne_zero fun _ ↦ by norm_num [P]
  let xV : Fin (4 - 1 - s.val) → ℂ :=
    (P.vibratingDSM s 1)⁻¹ *ᵥ ((1 : ℂ) • vibratingInput ℂ 4 s)
  have hAxV : P.vibratingDSM s 1 *ᵥ xV = vibratingInput ℂ 4 s := by
    change P.vibratingDSM s 1 *ᵥ ((P.vibratingDSM s 1)⁻¹ *ᵥ _) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hV),
      Matrix.one_mulVec, one_smul]
  let faVec := stoppedAbsorberForce P 0 s 1 (1 : ℂ)
  let xR : Fin s.val → ℂ := (P.resonatingDSM s 1)⁻¹ *ᵥ (faVec • resonatingInput ℂ 0 s)
  let xVec := assembleSubvecs s xR 0 xV
  have hBal : IsPhasorBalance P 0 1 (1 : ℂ) faVec xVec := by
    have hp : (0 : Fin 4) < s := by decide
    have hs : s.val + 1 < 4 := by decide
    rw [isPhasorBalance_normal_iff P hp hs 1 (1 : ℂ) faVec xVec]
    have hR : P.resonatingDSM s 1 *ᵥ xR = faVec • resonatingInput ℂ 0 s := by
      change P.resonatingDSM s 1 *ᵥ ((P.resonatingDSM s 1)⁻¹ *ᵥ _) = _
      rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hRunit), Matrix.one_mulVec]
    have hres : resonatingSubvec s xVec = xR := resonatingSubvec_assembleSubvecs s xR 0 xV
    have hvib : vibratingSubvec s xVec = xV := vibratingSubvec_assembleSubvecs s xR 0 xV
    have hxs : xVec s = 0 := assembleSubvecs_target s xR 0 xV
    have htr : P.resonatingTransfer 0 s 1 ≠ 0 :=
      resonatingTransfer_ne_zero_of_pos_damping P hp one_ne_zero fun _ ↦ by norm_num [P]
    refine ⟨by simpa [hres, hxs] using hR, ?_, by simpa [hvib, hxs] using hAxV⟩
    have hdotR : dotProduct (P.resonatingCoupling s 1) xR =
        faVec * P.resonatingTransfer 0 s 1 := by
      dsimp only [xR]
      rw [Matrix.mulVec_smul, dotProduct_smul, MassSpringChain.resonatingTransfer_def, smul_eq_mul]
    have hdotV : dotProduct (P.vibratingCoupling s 1) xV = P.vibratingTransfer s 1 := by
      simp [MassSpringChain.vibratingTransfer_def, xV]
    rw [hres, hvib, hxs, mul_zero, add_zero, hdotR, hdotV]
    simp only [faVec, stoppedAbsorberForce_def, stoppedAbsorberForceNormal_def, hs, ↓reduceIte]
    field_simp [htr]; ring
  let i0 : Fin (4 - 1 - s.val) := ⟨0, by decide⟩
  let i1 : Fin (4 - 1 - s.val) := ⟨1, by decide⟩
  have hsum2 : ∀ f : Fin (4 - 1 - s.val) → ℂ, ∑ k, f k = f i0 + f i1 := fun f ↦ by
    have hfin : (Finset.univ : Finset (Fin (4 - 1 - s.val))) = {i0, i1} := by
      ext k; fin_cases k <;> simp [i0, i1]
    rw [hfin, Finset.sum_pair (by decide : i0 ≠ i1)]
  have hrow0 : P.vibratingDSM s 1 i0 i0 * xV i0 + P.vibratingDSM s 1 i0 i1 * xV i1 = 0 := by
    have h := congr_fun hAxV i0
    simpa [Matrix.mulVec, dotProduct, hsum2, vibratingInput_apply, s, i0, i1] using h
  have hrow1 : P.vibratingDSM s 1 i1 i0 * xV i0 + P.vibratingDSM s 1 i1 i1 * xV i1 = 1 := by
    have h := congr_fun hAxV i1
    simpa [Matrix.mulVec, dotProduct, hsum2, vibratingInput_apply, s, i0, i1] using h
  have hAV00 : P.vibratingDSM s 1 i0 i0 = 1 + Complex.I * 2 := by
    simp only [MassSpringChain.vibratingDSM_apply, MassSpringChain.dynamicStiffness_apply,
      MassSpringChain.dampingMatrix_apply, MassSpringChain.stiffnessMatrix_apply,
      chainTridiagonal_apply, P, s, i0]; norm_num; ring
  have hAV01 : P.vibratingDSM s 1 i0 i1 = -(1 + Complex.I) := by
    simp only [MassSpringChain.vibratingDSM_apply, MassSpringChain.dynamicStiffness_apply,
      MassSpringChain.dampingMatrix_apply, MassSpringChain.stiffnessMatrix_apply,
      chainTridiagonal_apply, P, s, i0, i1]; norm_num
  have hAV10 : P.vibratingDSM s 1 i1 i0 = -(1 + Complex.I) := by
    simp only [MassSpringChain.vibratingDSM_apply, MassSpringChain.dynamicStiffness_apply,
      MassSpringChain.dampingMatrix_apply, MassSpringChain.stiffnessMatrix_apply,
      chainTridiagonal_apply, P, s, i0, i1]; norm_num
  have hAV11 : P.vibratingDSM s 1 i1 i1 = 1 + Complex.I * 2 := by
    simp only [MassSpringChain.vibratingDSM_apply, MassSpringChain.dynamicStiffness_apply,
      MassSpringChain.dampingMatrix_apply, MassSpringChain.stiffnessMatrix_apply,
      chainTridiagonal_apply, P, s, i1]; norm_num; ring
  have hdiff_ne : xV i1 - xV i0 ≠ 0 := by
    intro hdiff
    have hx_eq : xV i1 = xV i0 := sub_eq_zero.mp hdiff
    have h1 := hrow0; have h2 := hrow1
    rw [hAV00, hAV01, hx_eq] at h1
    rw [hAV10, hAV11, hx_eq] at h2
    have hI : Complex.I * xV i0 = 0 := by linear_combination h1
    have hx0 : xV i0 = 0 := (mul_eq_zero.mp hI).resolve_left Complex.I_ne_zero
    rw [hx0, mul_zero, mul_zero, add_zero] at h2
    exact zero_ne_one h2
  refine ⟨hP, by omega, by omega, faVec, xVec, hBal, assembleSubvecs_target s xR 0 xV, ?_⟩
  rw [linkEnergyMax_stopped_vibrating P (by decide : (0 : Fin 4) < s) one_ne_zero
    (fun _ ↦ by norm_num [P]) hBal (assembleSubvecs_target s xR 0 xV) (by decide : s.val < 3)]
  have htrue : dotProduct (vibratingExtendedBasis ℂ s (3 + 1) - vibratingExtendedBasis ℂ s 3) xV =
      xV i1 - xV i0 := by
    simp only [dotProduct, hsum2, Pi.sub_apply, vibratingExtendedBasis_apply, s, i0, i1]
    norm_num; ring
  have hlit : dotProduct (litVec 4 - litVec 3) xV = 0 := by
    simp only [dotProduct, hsum2, Pi.sub_apply, litVec, s, i0, i1]
    norm_num
  have h3val : (3 : Fin 5).val = 3 := rfl
  rw [h3val]
  dsimp only [xV] at htrue hlit
  rw [htrue, hlit, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero,
    show (1 / 2 : ℝ) * P.stiffness 3 = 1 / 2 by norm_num [P]]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hdiff_ne))

end Papers.arxiv_2505_23608
