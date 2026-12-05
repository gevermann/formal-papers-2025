module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal O. Vontobel, "Understanding the
   ratio of the partition sum to its Bethe approximation via double covers", arXiv:2509.19910
   (v1), https://arxiv.org/abs/2509.19910. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2509_19910.RegularLogSupermodular
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Loop-Calculus Transform and Cycle-Code Weight Expansion

Formalizes Section V-C (`sec:class:log:supermodular:nfg:1:LCT:1`) of Pascal O. Vontobel,
*Understanding the Ratio of the Partition Sum to its Bethe Approximation via Double Covers*
(`arXiv:2509.19910v1`).

## Main declarations

- `hadamardLCTPotential`, `lctNFG`: the Forney–Vontobel loop-calculus transform (LCT) at uniform
  SPA beliefs $b_e(0) = b_e(1) = 1/2$.
- `partitionSum_lctNFG`: Plancherel invariance $Z(\mathcal{N}_{\mathrm{LCT}}) = Z(\mathcal{N})$
  for arbitrary closed binary normal factor graphs.
- `ternaryPotentialLCT`, `hadamardLCTPotential_ternary_eq`: explicit LCT local function
  $f_0^{\mathrm{LCT}}$ for $1/5 \le \theta \le 1$ (Lemma 2).
- `incidenceMatrix`, `lctCycleCode`, `validLCTConfig_iff_mem_cycleCode`: equivalence between
  valid configurations of $\mathcal{N}_{\mathrm{LCT}}$ and codewords of the $(2,3)$-regular
  binary LDPC cycle code $\mathcal{C}_{\mathrm{LCT}} = \ker_{\mathbb{F}_2}(\mathbf{H})$
  (Remark 2).
- `globalFun_lctNFG_of_mem_cycleCode`, `lct_ratio_bounds`, `partitionSum_eq_bethe_mul_cycleCodeSum`:
  exact Hamming-weight formula $g_{\mathrm{LCT}}(\mathbf{a}) = Z_{\mathrm{B}}(\mathcal{N})
  ((2 - 2\theta)/(2 + 6\theta))^{w_{\mathrm{H}}(\mathbf{a})}$, decay bound $\le 1/2$, and
  loop-series expansion of $Z(\mathcal{N})$ (Lemma 3).

## Source correspondence

- Section V-C (`sec:class:log:supermodular:nfg:1:LCT:1`): `hadamardLCTPotential`, `lctNFG`,
  `partitionSum_lctNFG`.
- Lemma 2 (`lemma:f:LCT:1`): `ternaryPotentialLCT`, `ternaryPotentialLCT_nonneg`,
  `hadamardLCTPotential_ternary_eq`.
- Remark 2 (`remark:lcd:valid:configurations:1`): `incidenceMatrix`, `lctCycleCode`,
  `validLCTConfig_iff_mem_cycleCode`.
- Lemma 3 (`lemma:gLCT:value:1`): `globalFun_lctNFG_of_mem_cycleCode`, `lct_ratio_bounds`,
  `partitionSum_eq_bethe_mul_cycleCodeSum`.
- Section V-C: `globalFun_lctNFG_zero`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_19910

open scoped BigOperators

section GeneralLCT

/-- Walsh–Hadamard character $(-1)^{a \cdot b}$ on `Bool`. -/
def hadamardSign (a b : Bool) : ℝ :=
  if a && b then -1 else 1

@[simp]
theorem hadamardSign_false_left (b : Bool) : hadamardSign false b = 1 := rfl

@[simp]
theorem hadamardSign_false_right (a : Bool) : hadamardSign a false = 1 := by
  cases a <;> rfl

@[simp]
theorem hadamardSign_true_true : hadamardSign true true = -1 := rfl

theorem hadamardSign_symm (a b : Bool) : hadamardSign a b = hadamardSign b a := by
  cases a <;> cases b <;> rfl

/-- Orthogonality of the $2 \times 2$ Walsh–Hadamard kernel:
$\frac{1}{2} \sum_{y \in \mathrm{Bool}} (-1)^{y \cdot x_1} (-1)^{y \cdot x_2}
= \delta_{x_1, x_2}$. -/
theorem half_sum_hadamardSign_mul (x₁ x₂ : Bool) :
    (1 / 2 : ℝ) * ∑ y : Bool, hadamardSign y x₁ * hadamardSign y x₂ =
      if x₁ = x₂ then 1 else 0 := by
  cases x₁ <;> cases x₂ <;> simp [hadamardSign]; norm_num

/-- Loop-calculus transform (LCT) of a $d$-ary binary local potential $\psi$ at uniform SPA
beliefs $b_e(0) = b_e(1) = 1/2$ (Forney–Vontobel 2011, Section VI.B):
$$\psi^{\mathrm{LCT}}(\tilde{\mathbf{a}})
= 2^{-d/2} \sum_{\mathbf{a} \in \{0, 1\}^d} \psi(\mathbf{a})
\prod_{i=0}^{d-1} (-1)^{\tilde{a}_i \cdot a_i}.$$ -/
noncomputable def hadamardLCTPotential {d : ℕ} (ψ : (Fin d → Bool) → ℝ)
    (y : Fin d → Bool) : ℝ :=
  (Real.sqrt 2)⁻¹ ^ d * ∑ x : Fin d → Bool, ψ x * ∏ i : Fin d, hadamardSign (y i) (x i)

/-- Unfolding lemma for `hadamardLCTPotential`. -/
theorem hadamardLCTPotential_def {d : ℕ} (ψ : (Fin d → Bool) → ℝ) (y : Fin d → Bool) :
    hadamardLCTPotential ψ y =
      (Real.sqrt 2)⁻¹ ^ d * ∑ x : Fin d → Bool, ψ x * ∏ i : Fin d, hadamardSign (y i) (x i) :=
  rfl

/-- The loop-calculus transformed normal factor graph $\mathcal{N}_{\mathrm{LCT}}$ associated
with a closed binary normal factor graph $\mathcal{N}$. -/
noncomputable def lctNFG {F E : Type*} (N : NormalFactorGraph F Empty E Bool) :
    NormalFactorGraph F Empty E Bool where
  arity := N.arity
  potential f := hadamardLCTPotential (N.potential f)
  halfAttach := N.halfAttach
  fullAttach := N.fullAttach
  portEquiv := N.portEquiv
  portEquiv_halfAttach := N.portEquiv_halfAttach
  portEquiv_fullAttach := N.portEquiv_fullAttach

@[simp]
theorem lctNFG_potential {F E : Type*} (N : NormalFactorGraph F Empty E Bool) (f : F) :
    (lctNFG N).potential f = hadamardLCTPotential (N.potential f) :=
  rfl

/-- Plancherel invariance of the partition sum under the loop-calculus transform (Section V-C):
$$Z(\mathcal{N}_{\mathrm{LCT}}) = Z(\mathcal{N})$$
for every closed binary normal factor graph $\mathcal{N}$. -/
theorem partitionSum_lctNFG {F E : Type*} [Fintype F] [Fintype E] [DecidableEq E]
    (N : NormalFactorGraph F Empty E Bool) :
    (lctNFG N).partitionSum = N.partitionSum := by
  classical
  have hsqrt2 : (Real.sqrt 2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  have hport_prod : ∀ (y : E → Bool) (x : (Σ f : F, Fin (N.arity f)) → Bool),
      (∏ f : F, ∏ i : Fin (N.arity f),
        hadamardSign (N.localConfig (fun e : Empty ⊕ E ↦ match e with
          | Sum.inl h => Empty.elim h
          | Sum.inr e => y e) f i) (x ⟨f, i⟩)) =
      ∏ e : E, (hadamardSign (y e) (x (N.fullAttach e false)) *
        hadamardSign (y e) (x (N.fullAttach e true))) := by
    intro y x
    rw [← Fintype.prod_sigma (fun p : Σ f : F, Fin (N.arity f) ↦
      hadamardSign (N.localConfig (fun e : Empty ⊕ E ↦ match e with
        | Sum.inl h => Empty.elim h
        | Sum.inr e => y e) p.1 p.2) (x p))]
    have heq : (∏ p : Σ f : F, Fin (N.arity f),
        hadamardSign (N.localConfig (fun e : Empty ⊕ E ↦ match e with
          | Sum.inl h => Empty.elim h
          | Sum.inr e => y e) p.1 p.2) (x p)) =
        ∏ q : Empty ⊕ (E × Bool),
          hadamardSign (match q with
            | Sum.inl h => Empty.elim h
            | Sum.inr (e, _) => y e) (x (N.portEquiv.symm q)) := by
      refine Fintype.prod_equiv N.portEquiv _ _ fun p ↦ ?_
      simp only [NormalFactorGraph.localConfig, NormalFactorGraph.edgeOfPort,
        Equiv.symm_apply_apply]
      generalize N.portEquiv p = v
      rcases v with h | ⟨e0, b0⟩
      · exact Empty.elim h
      · rfl
    rw [heq, Fintype.prod_sum_type, Fintype.prod_empty, one_mul, Fintype.prod_prod_type]
    simp_rw [Fintype.prod_bool]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    have hfalse : N.portEquiv.symm (Sum.inr (e, false)) = N.fullAttach e false := by
      apply N.portEquiv.injective
      rw [Equiv.apply_symm_apply, N.portEquiv_fullAttach]
    have htrue : N.portEquiv.symm (Sum.inr (e, true)) = N.fullAttach e true := by
      apply N.portEquiv.injective
      rw [Equiv.apply_symm_apply, N.portEquiv_fullAttach]
    rw [hfalse, htrue, mul_comm]
  have hcard_ports : ∑ f : F, N.arity f = 2 * Fintype.card E := by
    have hc := Fintype.card_congr N.portEquiv
    simp only [Fintype.card_sigma, Fintype.card_fin, Fintype.card_sum, Fintype.card_empty,
      zero_add, Fintype.card_prod, Fintype.card_bool] at hc
    linarith
  have hscale : (∏ f : F, (Real.sqrt 2)⁻¹ ^ N.arity f) = ∏ _e : E, (1 / 2 : ℝ) := by
    rw [Finset.prod_pow_eq_pow_sum, hcard_ports, pow_mul, hsqrt2, Finset.prod_const,
      Finset.card_univ]
  let eCfg : NormalFactorGraph.Config Empty E Bool ≃ (E → Bool) :=
    { toFun := fun a e ↦ a (Sum.inr e)
      invFun := fun y e ↦ match e with
        | Sum.inl h => Empty.elim h
        | Sum.inr e => y e
      left_inv := fun a ↦ funext fun e ↦ by
        rcases e with h | e
        · exact Empty.elim h
        · rfl
      right_inv := fun _ ↦ rfl }
  have hlct_expand : (lctNFG N).partitionSum =
      ∑ x : (Σ f : F, Fin (N.arity f)) → Bool,
        (∏ f : F, N.potential f (fun i ↦ x ⟨f, i⟩)) *
          ∏ e : E, (if x (N.fullAttach e false) = x (N.fullAttach e true) then (1 : ℝ) else 0) := by
    trans (∑ y : E → Bool,
      ∏ f : F, (Real.sqrt 2)⁻¹ ^ N.arity f *
        ∑ xf : Fin (N.arity f) → Bool, N.potential f xf *
          ∏ i : Fin (N.arity f), hadamardSign (N.localConfig (eCfg.symm y) f i) (xf i))
    · simp only [NormalFactorGraph.partitionSum, NormalFactorGraph.globalFun, lctNFG,
        hadamardLCTPotential]
      refine Fintype.sum_equiv eCfg _ _ fun a ↦ ?_
      congr 1; funext f; congr 1; refine Finset.sum_congr rfl fun xf _ ↦ ?_; congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [NormalFactorGraph.localConfig, NormalFactorGraph.edgeOfPort, eCfg.symm_apply_apply]
    simp_rw [Finset.prod_mul_distrib, hscale, ← Finset.mul_sum]
    have hpi : ∀ y : E → Bool,
        (∏ f : F, ∑ xf : Fin (N.arity f) → Bool, N.potential f xf *
          ∏ i : Fin (N.arity f), hadamardSign (N.localConfig (eCfg.symm y) f i) (xf i)) =
        ∑ x : (Σ f : F, Fin (N.arity f)) → Bool,
          (∏ f : F, N.potential f (fun i ↦ x ⟨f, i⟩)) *
            ∏ f : F, ∏ i : Fin (N.arity f),
              hadamardSign (N.localConfig (eCfg.symm y) f i) (x ⟨f, i⟩) := by
      intro y
      rw [Fintype.prod_sum]
      refine (Fintype.sum_equiv (Equiv.piCurry (fun (f : F) (_ : Fin (N.arity f)) ↦ Bool))
        _ _ fun x ↦ ?_).symm
      rw [← Finset.prod_mul_distrib]
      rfl
    trans (∑ x : (Σ f : F, Fin (N.arity f)) → Bool,
        (∏ f : F, N.potential f (fun i ↦ x ⟨f, i⟩)) *
          ((∏ _e : E, (1 / 2 : ℝ)) * ∑ y : E → Bool,
            ∏ f : F, ∏ i : Fin (N.arity f),
              hadamardSign (N.localConfig (eCfg.symm y) f i) (x ⟨f, i⟩)))
    · simp_rw [hpi, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hr : ∀ y : E → Bool,
          (∏ _e : E, (1 / 2 : ℝ)) *
            ((∏ f : F, N.potential f (fun i ↦ x ⟨f, i⟩)) *
              ∏ f : F, ∏ i : Fin (N.arity f),
                hadamardSign (N.localConfig (eCfg.symm y) f i) (x ⟨f, i⟩)) =
          (∏ f : F, N.potential f (fun i ↦ x ⟨f, i⟩)) *
            ((∏ _e : E, (1 / 2 : ℝ)) *
              ∏ f : F, ∏ i : Fin (N.arity f),
                hadamardSign (N.localConfig (eCfg.symm y) f i) (x ⟨f, i⟩)) := fun _ ↦ by ring
      simp_rw [hr]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    congr 1
    have hport' : ∀ y : E → Bool,
        (∏ f : F, ∏ i : Fin (N.arity f),
          hadamardSign (N.localConfig (eCfg.symm y) f i) (x ⟨f, i⟩)) =
        ∏ e : E, (hadamardSign (y e) (x (N.fullAttach e false)) *
          hadamardSign (y e) (x (N.fullAttach e true))) :=
      fun y ↦ hport_prod y x
    simp_rw [hport']
    rw [← Fintype.prod_sum (fun e (b : Bool) ↦
      hadamardSign b (x (N.fullAttach e false)) * hadamardSign b (x (N.fullAttach e true)))]
    simp_rw [← Finset.prod_mul_distrib, half_sum_hadamardSign_mul]
  rw [hlct_expand]
  -- Collapse the sum over port assignments to edge assignments
  have hcollapse : (∑ x : (Σ f : F, Fin (N.arity f)) → Bool,
      (∏ f : F, N.potential f (fun i ↦ x ⟨f, i⟩)) *
        ∏ e : E, (if x (N.fullAttach e false) = x (N.fullAttach e true) then (1 : ℝ) else 0)) =
      ∑ y : E → Bool, ∏ f : F, N.potential f (N.localConfig (eCfg.symm y) f) := by
    let lift : (E → Bool) → ((Σ f : F, Fin (N.arity f)) → Bool) := fun y p ↦
      match N.portEquiv p with
      | Sum.inl h => Empty.elim h
      | Sum.inr (e, _) => y e
    have hlift_inj : Function.Injective lift := by
      intro y1 y2 h
      funext e
      have h0 := congr_fun h (N.fullAttach e false)
      simpa [lift, N.portEquiv_fullAttach] using h0
    trans (∑ x ∈ Finset.univ.image lift,
      (∏ f : F, N.potential f (fun i ↦ x ⟨f, i⟩)) *
        ∏ e : E, (if x (N.fullAttach e false) = x (N.fullAttach e true) then (1 : ℝ) else 0))
    · symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
      rw [Finset.mem_image] at hx
      push Not at hx
      have hne : ∃ e : E, x (N.fullAttach e false) ≠ x (N.fullAttach e true) := by
        by_contra hall
        push Not at hall
        refine hx (fun e ↦ x (N.fullAttach e false)) (Finset.mem_univ _) ?_
        funext p
        cases hq : N.portEquiv p with
        | inl h => exact Empty.elim h
        | inr eb =>
          rcases eb with ⟨e, _ | _⟩
          · have hpf : N.fullAttach e false = p := by
              apply N.portEquiv.injective
              rw [N.portEquiv_fullAttach, hq]
            simp [lift, hq, hpf]
          · have hpt : N.fullAttach e true = p := by
              apply N.portEquiv.injective
              rw [N.portEquiv_fullAttach, hq]
            simp [lift, hq, hpt, hall e]
      rcases hne with ⟨e0, he0⟩
      have hzero : (∏ e : E,
          (if x (N.fullAttach e false) = x (N.fullAttach e true) then (1 : ℝ) else 0)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ e0) (ite_eq_right_iff.mpr fun h ↦ absurd h he0)
      rw [hzero, mul_zero]
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ hlift_inj h)]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hagree : (∏ e : E,
          (if lift y (N.fullAttach e false) = lift y (N.fullAttach e true) then (1 : ℝ) else 0)) =
          1 := by
        refine Finset.prod_eq_one fun e _ ↦ ?_
        simp [lift, N.portEquiv_fullAttach]
      rw [hagree, mul_one]
      congr 1; funext f; congr 1; funext i
      simp only [lift, NormalFactorGraph.localConfig, NormalFactorGraph.edgeOfPort, eCfg]
      cases hq : N.portEquiv ⟨f, i⟩ with
      | inl h => exact Empty.elim h
      | inr eb => rcases eb with ⟨e0, b0⟩; rfl
  rw [hcollapse]
  simp only [NormalFactorGraph.partitionSum, NormalFactorGraph.globalFun]
  refine (Fintype.sum_equiv eCfg
    (fun a ↦ ∏ f : F, N.potential f (N.localConfig a f))
    (fun y ↦ ∏ f : F, N.potential f (N.localConfig (eCfg.symm y) f))
    fun a ↦ ?_).symm
  congr 1
  funext f
  congr 1
  funext i
  simp only [NormalFactorGraph.localConfig, NormalFactorGraph.edgeOfPort, eCfg]
  rcases N.portEquiv ⟨f, i⟩ with h | eb
  · exact Empty.elim h
  · rfl

end GeneralLCT

section RegularLCT

/-! ### Lemma 2 (`lemma:f:LCT:1`), Remark 2 (`remark:lcd:valid:configurations:1`),
and Lemma 3 (`lemma:gLCT:value:1`) -/

/-- Explicit LCT local function $f_0^{\mathrm{LCT}}(a_1, a_2, a_3)$ from Lemma 2
(`lemma:f:LCT:1`) for $1/5 \le \theta \le 1$:
- $\frac{2 + 6\theta}{\sqrt{8}}$ if $(a_1, a_2, a_3) = (0, 0, 0)$,
- $\frac{2 - 2\theta}{\sqrt{8}}$ if $(a_1, a_2, a_3) \in \{(0, 1, 1), (1, 0, 1), (1, 1, 0)\}$,
- $0$ otherwise. -/
noncomputable def ternaryPotentialLCT (θ : ℝ) (y : Fin 3 → Bool) : ℝ :=
  match y 0, y 1, y 2 with
  | false, false, false => (2 + 6 * θ) / Real.sqrt 8
  | false, true, true => (2 - 2 * θ) / Real.sqrt 8
  | true, false, true => (2 - 2 * θ) / Real.sqrt 8
  | true, true, false => (2 - 2 * θ) / Real.sqrt 8
  | _, _, _ => 0

/-- Unfolding lemma for `ternaryPotentialLCT`. -/
theorem ternaryPotentialLCT_def (θ : ℝ) (y : Fin 3 → Bool) :
    ternaryPotentialLCT θ y =
      match y 0, y 1, y 2 with
      | false, false, false => (2 + 6 * θ) / Real.sqrt 8
      | false, true, true => (2 - 2 * θ) / Real.sqrt 8
      | true, false, true => (2 - 2 * θ) / Real.sqrt 8
      | true, true, false => (2 - 2 * θ) / Real.sqrt 8
      | _, _, _ => 0 :=
  rfl

/-- Non-negativity of the LCT local potential $f_0^{\mathrm{LCT}}$ for $1/5 \le \theta \le 1$
(Lemma 2). -/
theorem ternaryPotentialLCT_nonneg {θ : ℝ} (hθ0 : 1 / 5 ≤ θ) (hθ1 : θ ≤ 1)
    (y : Fin 3 → Bool) : 0 ≤ ternaryPotentialLCT θ y := by
  rcases hy0 : y 0 with _ | _ <;> rcases hy1 : y 1 with _ | _ <;> rcases hy2 : y 2 with _ | _ <;>
    simp only [ternaryPotentialLCT, hy0, hy1, hy2]
  all_goals first | exact le_rfl | exact div_nonneg (by linarith) (Real.sqrt_nonneg _)

private theorem inv_sqrt2_cube_eq_inv_sqrt8 :
    (Real.sqrt 2)⁻¹ ^ 3 = (Real.sqrt 8)⁻¹ := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have hpos2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hpos8 : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  have hcube : Real.sqrt 2 ^ 3 = Real.sqrt 8 := by
    have hsq : (Real.sqrt 2 ^ 3) ^ 2 = Real.sqrt 8 ^ 2 := by
      calc
        (Real.sqrt 2 ^ 3) ^ 2 = (Real.sqrt 2 ^ 2) ^ 3 := by ring
        _ = 8 := by rw [h2]; norm_num
        _ = Real.sqrt 8 ^ 2 := h8.symm
    nlinarith [pow_pos hpos2 3]
  rw [inv_pow, hcube]

private def mkFin3Bool (a b c : Bool) : Fin 3 → Bool
  | 0 => a
  | 1 => b
  | 2 => c

private theorem sum_fin3_bool (g : (Fin 3 → Bool) → ℝ) :
    (∑ y : Fin 3 → Bool, g y) =
      g (mkFin3Bool false false false) + g (mkFin3Bool false false true) +
      g (mkFin3Bool false true false) + g (mkFin3Bool false true true) +
      g (mkFin3Bool true false false) + g (mkFin3Bool true false true) +
      g (mkFin3Bool true true false) + g (mkFin3Bool true true true) := by
  let e : (Fin 3 → Bool) ≃ Bool × Bool × Bool :=
    { toFun := fun y ↦ (y 0, y 1, y 2)
      invFun := fun p ↦ mkFin3Bool p.1 p.2.1 p.2.2
      left_inv := fun y ↦ funext fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [Fintype.sum_equiv e _ (fun p ↦ g (mkFin3Bool p.1 p.2.1 p.2.2))
    (fun y ↦ by congr 1; exact (e.left_inv y).symm)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  ring

/-- Lemma 2 (`lemma:f:LCT:1`): the loop-calculus transform of `ternaryLogSupermodularPotential θ`
based on $\Lambda = \Lambda_0 = 1$ equals `ternaryPotentialLCT θ`. -/
theorem hadamardLCTPotential_ternary_eq (θ : ℝ) (y : Fin 3 → Bool) :
    hadamardLCTPotential (ternaryLogSupermodularPotential θ) y = ternaryPotentialLCT θ y := by
  simp only [hadamardLCTPotential, inv_sqrt2_cube_eq_inv_sqrt8, sum_fin3_bool,
    Fin.prod_univ_three]
  rcases hy0 : y 0 with _ | _ <;> rcases hy1 : y 1 with _ | _ <;> rcases hy2 : y 2 with _ | _ <;>
    simp only [mkFin3Bool, ternaryLogSupermodularPotential, ternaryPotentialLCT, hadamardSign,
      hy0, hy1, hy2, Bool.false_and, Bool.true_and, ↓reduceIte, Bool.false_eq_true,
      Bool.true_eq_false, and_self, and_false, false_and, inv_mul_eq_div]
  all_goals ring

/-- Modulo-$2$ node-edge incidence matrix $\mathbf{H} \in \mathbb{F}_2^{F \times E}$ of a closed
normal factor graph $\mathcal{N}$: entry $(f, e)$ is the parity of the number of ports of node
`f` incident on edge `e` (Remark 2). -/
def incidenceMatrix {F E : Type*} [DecidableEq E] (N : NormalFactorGraph F Empty E Bool) :
    Matrix F E (ZMod 2) :=
  Matrix.of fun f e ↦
    (Finset.univ.filter fun i : Fin (N.arity f) ↦ N.edgeOfPort f i = Sum.inr e).card

/-- The binary linear cycle code $\mathcal{C}_{\mathrm{LCT}} = \ker_{\mathbb{F}_2}(\mathbf{H})$
of a $(2,3)$-regular closed normal factor graph $\mathcal{N}$ (Remark 2). -/
def lctCycleCode {F E : Type*} [Fintype E] [DecidableEq E]
    (N : NormalFactorGraph F Empty E Bool) : Submodule (ZMod 2) (E → ZMod 2) :=
  LinearMap.ker (Matrix.mulVecLin (incidenceMatrix N))

@[simp]
theorem mem_lctCycleCode_iff {F E : Type*} [Fintype E] [DecidableEq E]
    (N : NormalFactorGraph F Empty E Bool) (c : E → ZMod 2) :
    c ∈ lctCycleCode N ↔ (incidenceMatrix N).mulVec c = 0 :=
  Iff.rfl

/-- Equivalence identifying binary edge configurations `E → Bool` with `ZMod 2` vectors
`E → ZMod 2` via `false ↦ 0` and `true ↦ 1`. -/
def boolToZMod2Equiv (E : Type*) : (E → Bool) ≃ (E → ZMod 2) where
  toFun a e := if a e then 1 else 0
  invFun v e := decide (v e = 1)
  left_inv a := funext fun e ↦ by
    suffices ∀ b : Bool, decide ((if b then (1 : ZMod 2) else 0) = 1) = b from this (a e)
    intro b
    cases b <;> rfl
  right_inv v := funext fun e ↦ by
    suffices ∀ b : ZMod 2, (if decide (b = 1) then (1 : ZMod 2) else 0) = b from this (v e)
    intro b
    fin_cases b <;> rfl

/-- Local validity predicate at a degree-$3$ node in $\mathcal{N}_{\mathrm{LCT}}$: an even number
($0$ or $2$) of incident edges carry `true` (`1`). -/
def IsEvenTernaryTriple (x : Fin 3 → Bool) : Prop :=
  (x 0 = false ∧ x 1 = false ∧ x 2 = false) ∨
  (x 0 = false ∧ x 1 = true ∧ x 2 = true) ∨
  (x 0 = true ∧ x 1 = false ∧ x 2 = true) ∨
  (x 0 = true ∧ x 1 = true ∧ x 2 = false)

/-- Unfolding lemma for `IsEvenTernaryTriple`. -/
theorem IsEvenTernaryTriple_def (x : Fin 3 → Bool) :
    IsEvenTernaryTriple x ↔
      (x 0 = false ∧ x 1 = false ∧ x 2 = false) ∨
      (x 0 = false ∧ x 1 = true ∧ x 2 = true) ∨
      (x 0 = true ∧ x 1 = false ∧ x 2 = true) ∨
      (x 0 = true ∧ x 1 = true ∧ x 2 = false) :=
  Iff.rfl

private theorem isEvenTernaryTriple_iff_zmod2 (x : Fin 3 → Bool) :
    IsEvenTernaryTriple x ↔
      ((if x 0 then (1 : ZMod 2) else 0) +
       (if x 1 then (1 : ZMod 2) else 0) +
       (if x 2 then (1 : ZMod 2) else 0)) = 0 := by
  suffices ∀ b0 b1 b2 : Bool,
      ((b0 = false ∧ b1 = false ∧ b2 = false) ∨
       (b0 = false ∧ b1 = true ∧ b2 = true) ∨
       (b0 = true ∧ b1 = false ∧ b2 = true) ∨
       (b0 = true ∧ b1 = true ∧ b2 = false)) ↔
      ((if b0 then (1 : ZMod 2) else 0) +
       (if b1 then (1 : ZMod 2) else 0) +
       (if b2 then (1 : ZMod 2) else 0)) = 0 from
    this (x 0) (x 1) (x 2)
  intro b0 b1 b2
  cases b0 <;> cases b1 <;> cases b2 <;> decide

private theorem hammingNorm_boolToZMod2 {ι : Type*} [Fintype ι] (x : ι → Bool) :
    hammingNorm (boolToZMod2Equiv ι x) = ∑ i : ι, if x i then 1 else 0 := by
  classical
  simp only [hammingNorm, boolToZMod2Equiv, Equiv.coe_fn_mk]
  trans (Finset.univ.filter fun i : ι ↦ (if x i then (1 : ZMod 2) else 0) ≠ 0).card
  · congr 1
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases x i <;> decide

private theorem edgeOfPort_inr {F E : Type*} (N : NormalFactorGraph F Empty E Bool)
    (p : Σ f : F, Fin (N.arity f)) :
    ∃ e : E, N.edgeOfPort p.1 p.2 = Sum.inr e := by
  simp only [NormalFactorGraph.edgeOfPort]
  rcases N.portEquiv p with h | ⟨e, _⟩
  · exact Empty.elim h
  · exact ⟨e, rfl⟩

private theorem node_dot_incidence_eq {F E : Type*} [Fintype E] [DecidableEq E]
    {N : NormalFactorGraph F Empty E Bool} {θ : ℝ}
    (_hN : IsRegularTernaryLogSupermodularNFG N θ)
    (a : NormalFactorGraph.Config Empty E Bool) (f : F) :
    (∑ e : E, incidenceMatrix N f e * (if a (Sum.inr e) then (1 : ZMod 2) else 0)) =
      ∑ i : Fin (N.arity f),
        if N.localConfig a f i then (1 : ZMod 2) else 0 := by
  simp only [incidenceMatrix, Matrix.of_apply, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases edgeOfPort_inr N ⟨f, i⟩ with ⟨e0, he0⟩
  simp only [NormalFactorGraph.localConfig, he0]
  rw [Finset.sum_eq_single e0]
  · simp
  · intro e _ hne
    simp [hne.symm]
  · intro hmem
    exact absurd (Finset.mem_univ e0) hmem

/-- Remark 2 (`remark:lcd:valid:configurations:1`):
valid configurations of $\mathcal{N}_{\mathrm{LCT}}$ (those with even parity at every function
node) are in exact bijection with codewords of the $(2,3)$-regular LDPC cycle code
$\mathcal{C}_{\mathrm{LCT}} = \ker_{\mathbb{F}_2}(\mathbf{H})$; for $1/5 \le \theta < 1$,
these are precisely the configurations with $g_{\mathrm{LCT}}(\mathbf{a}) \ne 0$. -/
theorem validLCTConfig_iff_mem_cycleCode {F E : Type*} [Fintype E] [DecidableEq E]
    {N : NormalFactorGraph F Empty E Bool} {θ : ℝ}
    (hN : IsRegularTernaryLogSupermodularNFG N θ)
    (a : NormalFactorGraph.Config Empty E Bool) :
    (∀ f : F, IsEvenTernaryTriple
      (fun i : Fin 3 ↦ N.localConfig a f ⟨i.1, (hN.arity_eq_three f).symm ▸ i.2⟩)) ↔
      boolToZMod2Equiv E (fun e ↦ a (Sum.inr e)) ∈ lctCycleCode N := by
  simp only [lctCycleCode, LinearMap.mem_ker, Matrix.mulVecLin_apply,
    boolToZMod2Equiv, Equiv.coe_fn_mk]
  rw [funext_iff]
  refine forall_congr' fun f ↦ ?_
  rw [Matrix.mulVec, dotProduct, Pi.zero_apply, isEvenTernaryTriple_iff_zmod2,
    node_dot_incidence_eq hN a f]
  have hfarity : N.arity f = 3 := hN.arity_eq_three f
  rw [← Equiv.sum_comp (finCongr hfarity).symm]
  simp only [Fin.sum_univ_three, finCongr_symm_apply, Fin.cast, Fin.val_zero, Fin.val_one,
    Fin.val_two, add_assoc]
  exact Iff.rfl

/-- For $1/5 \le \theta < 1$, a configuration $\mathbf{a}$ has nonzero LCT global function value
$g_{\mathrm{LCT}}(\mathbf{a}) \ne 0$ if and only if $\mathbf{a} \in \mathcal{C}_{\mathrm{LCT}}$. -/
theorem globalFun_lctNFG_ne_zero_iff {F E : Type*} [Fintype F] [Fintype E] [DecidableEq E]
    {N : NormalFactorGraph F Empty E Bool} {θ : ℝ}
    (hN : IsRegularTernaryLogSupermodularNFG N θ) (hθ0 : 1 / 5 ≤ θ) (hθ1 : θ < 1)
    (a : NormalFactorGraph.Config Empty E Bool) :
    (lctNFG N).globalFun a ≠ 0 ↔
      boolToZMod2Equiv E (fun e ↦ a (Sum.inr e)) ∈ lctCycleCode N := by
  have hα : (2 + 6 * θ) / Real.sqrt 8 ≠ 0 := by positivity
  have hβ : (2 - 2 * θ) / Real.sqrt 8 ≠ 0 := by
    have : 0 < 2 - 2 * θ := by linarith
    positivity
  rw [← validLCTConfig_iff_mem_cycleCode hN a]
  simp only [NormalFactorGraph.globalFun, lctNFG, Finset.prod_ne_zero_iff, Finset.mem_univ,
    true_implies]
  refine forall_congr' fun f ↦ ?_
  have hfarity : N.arity f = 3 := hN.arity_eq_three f
  have hpot : hadamardLCTPotential (N.potential f) (N.localConfig a f) =
      ternaryPotentialLCT θ (fun i : Fin 3 ↦ N.localConfig a f ⟨i.1, hfarity.symm ▸ i.2⟩) := by
    let eIdx : Fin (N.arity f) ≃ Fin 3 := finCongr hfarity
    have heq : hadamardLCTPotential (N.potential f) (N.localConfig a f) =
        hadamardLCTPotential (ternaryLogSupermodularPotential θ)
          (fun i : Fin 3 ↦ N.localConfig a f ⟨i.1, hfarity.symm ▸ i.2⟩) := by
      simp only [hadamardLCTPotential, hfarity]
      congr 1
      refine Fintype.sum_equiv (Equiv.piCongrLeft' (fun _ ↦ Bool) eIdx) _ _ fun x ↦ ?_
      rw [hN.potential_eq f x]
      congr 1
      refine Fintype.prod_equiv eIdx _ _ fun i ↦ ?_
      simp [Equiv.piCongrLeft'_apply, eIdx]
    rw [heq, hadamardLCTPotential_ternary_eq]
  change hadamardLCTPotential (N.potential f) (N.localConfig a f) ≠ 0 ↔ _
  rw [hpot]
  set y : Fin 3 → Bool := fun i : Fin 3 ↦ N.localConfig a f ⟨i.1, hfarity.symm ▸ i.2⟩
  rcases hy0 : y 0 with _ | _ <;> rcases hy1 : y 1 with _ | _ <;> rcases hy2 : y 2 with _ | _ <;>
    simp [ternaryPotentialLCT, IsEvenTernaryTriple, hy0, hy1, hy2, hα, hβ]

/-- Lemma 3 (`lemma:gLCT:value:1`): for any valid configuration
$\mathbf{a} \in \mathcal{C}_{\mathrm{LCT}}$,
$$g_{\mathrm{LCT}}(\mathbf{a})
= Z_{\mathrm{B}}(\mathcal{N}) \cdot
\left(\frac{2 - 2\theta}{2 + 6\theta}\right)^{w_{\mathrm{H}}(\mathbf{a})},$$
where $w_{\mathrm{H}}(\mathbf{a})$ is the Hamming weight of $\mathbf{a}$. -/
theorem globalFun_lctNFG_of_mem_cycleCode {F E : Type*} [Fintype F] [Fintype E]
    [DecidableEq E] {N : NormalFactorGraph F Empty E Bool} {θ : ℝ}
    (hN : IsRegularTernaryLogSupermodularNFG N θ) (hθ0 : 1 / 5 ≤ θ) (hθ1 : θ ≤ 1)
    {a : NormalFactorGraph.Config Empty E Bool}
    (ha : boolToZMod2Equiv E (fun e ↦ a (Sum.inr e)) ∈ lctCycleCode N) :
    (lctNFG N).globalFun a =
      N.spaBethePartitionSum (uniformSPAMessage 1) *
        ((2 - 2 * θ) / (2 + 6 * θ)) ^
          hammingNorm (boolToZMod2Equiv E (fun e ↦ a (Sum.inr e))) := by
  have heven := (validLCTConfig_iff_mem_cycleCode hN a).mpr ha
  have hα_pos : 0 < (2 + 6 * θ) / Real.sqrt 8 := by positivity
  set α : ℝ := (2 + 6 * θ) / Real.sqrt 8
  set β : ℝ := (2 - 2 * θ) / Real.sqrt 8
  -- At each node f, `ternaryPotentialLCT θ y_f = α * (β / α) ^ (hammingNorm y_f / 2)`
  have hnode : ∀ f : F, (lctNFG N).potential f (N.localConfig a f) =
      α * (β / α) ^ (hammingNorm (boolToZMod2Equiv (Fin 3) (fun i : Fin 3 ↦
        N.localConfig a f ⟨i.1, (hN.arity_eq_three f).symm ▸ i.2⟩)) / 2) := by
    intro f
    have hfarity : N.arity f = 3 := hN.arity_eq_three f
    let eIdx : Fin (N.arity f) ≃ Fin 3 := finCongr hfarity
    have hpot : (lctNFG N).potential f (N.localConfig a f) =
        ternaryPotentialLCT θ (fun i : Fin 3 ↦ N.localConfig a f ⟨i.1, hfarity.symm ▸ i.2⟩) := by
      simp only [lctNFG, hadamardLCTPotential, hfarity]
      rw [← hadamardLCTPotential_ternary_eq]
      simp only [hadamardLCTPotential]
      congr 1
      refine Fintype.sum_equiv (Equiv.piCongrLeft' (fun _ ↦ Bool) eIdx) _ _ fun x ↦ ?_
      rw [hN.potential_eq f x]
      congr 1
      refine Fintype.prod_equiv eIdx _ _ fun i ↦ ?_
      simp [Equiv.piCongrLeft'_apply, eIdx]
    rw [hpot]
    have hf := heven f
    set y : Fin 3 → Bool := fun i : Fin 3 ↦ N.localConfig a f ⟨i.1, hfarity.symm ▸ i.2⟩
    rcases hf with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
    · simp only [ternaryPotentialLCT, hammingNorm_boolToZMod2,
        Fin.sum_univ_three, h0, h1, h2]
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add, add_zero, Nat.zero_div,
        Nat.reduceAdd, Nat.div_self (by norm_num : 0 < 2), pow_zero, pow_one, mul_one]
      first | rfl | exact (mul_div_cancel₀ β hα_pos.ne').symm
  -- Double-counting: the sum of local `hammingNorm / 2` over nodes equals global `hammingNorm`
  have hcount : (∑ f : F, hammingNorm (boolToZMod2Equiv (Fin 3) (fun i : Fin 3 ↦
      N.localConfig a f ⟨i.1, (hN.arity_eq_three f).symm ▸ i.2⟩)) / 2) =
      hammingNorm (boolToZMod2Equiv E (fun e ↦ a (Sum.inr e))) := by
    have htwice : 2 * (∑ f : F, hammingNorm (boolToZMod2Equiv (Fin 3) (fun i : Fin 3 ↦
        N.localConfig a f ⟨i.1, (hN.arity_eq_three f).symm ▸ i.2⟩)) / 2) =
        2 * hammingNorm (boolToZMod2Equiv E (fun e ↦ a (Sum.inr e))) := by
      have hdiv2 : ∀ f : F, 2 * (hammingNorm (boolToZMod2Equiv (Fin 3) (fun i : Fin 3 ↦
          N.localConfig a f ⟨i.1, (hN.arity_eq_three f).symm ▸ i.2⟩)) / 2) =
          hammingNorm (boolToZMod2Equiv (Fin 3) (fun i : Fin 3 ↦
            N.localConfig a f ⟨i.1, (hN.arity_eq_three f).symm ▸ i.2⟩)) := by
        intro f
        have hf := heven f
        set y : Fin 3 → Bool := fun i : Fin 3 ↦
          N.localConfig a f ⟨i.1, (hN.arity_eq_three f).symm ▸ i.2⟩
        rcases hf with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
          · simp only [hammingNorm_boolToZMod2, Fin.sum_univ_three, h0, h1, h2]
            decide
      rw [Finset.mul_sum]
      simp_rw [hdiv2]
      have hport_sum : (∑ f : F, hammingNorm (boolToZMod2Equiv (Fin 3) (fun i : Fin 3 ↦
          N.localConfig a f ⟨i.1, (hN.arity_eq_three f).symm ▸ i.2⟩))) =
          ∑ p : Σ f : F, Fin (N.arity f), if N.localConfig a p.1 p.2 then 1 else 0 := by
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        have hfarity : N.arity f = 3 := hN.arity_eq_three f
        simp only [hammingNorm_boolToZMod2]
        rw [← Equiv.sum_comp (finCongr hfarity).symm]
        rfl
      rw [hport_sum]
      have heq_edges : (∑ p : Σ f : F, Fin (N.arity f),
          if N.localConfig a p.1 p.2 then (1 : ℕ) else 0) =
          ∑ q : Empty ⊕ (E × Bool),
            if (match q with
              | Sum.inl h => Empty.elim h
              | Sum.inr (e, _) => a (Sum.inr e)) then (1 : ℕ) else 0 := by
        refine Fintype.sum_equiv N.portEquiv _ _ fun p ↦ ?_
        rcases edgeOfPort_inr N p with ⟨e0, he0⟩
        simp only [NormalFactorGraph.localConfig, he0]
        have hq : N.portEquiv p = Sum.inr (e0, true) ∨ N.portEquiv p = Sum.inr (e0, false) := by
          simp only [NormalFactorGraph.edgeOfPort] at he0
          rcases hpq : N.portEquiv p with h | ⟨e1, b1⟩
          · exact Empty.elim h
          · rw [hpq] at he0
            simp only [Sum.inr.injEq] at he0
            subst he0
            cases b1 <;> simp
        rcases hq with hq | hq <;> simp [hq]
      rw [heq_edges, Fintype.sum_sum_type, Fintype.sum_empty, zero_add, Fintype.sum_prod_type]
      dsimp only
      simp only [Fintype.sum_bool, hammingNorm_boolToZMod2, ← Finset.sum_add_distrib, two_mul]
    linarith
  rw [NormalFactorGraph.globalFun]
  trans (∏ f : F, α * (β / α) ^ (hammingNorm (boolToZMod2Equiv (Fin 3) (fun i : Fin 3 ↦
      N.localConfig a f ⟨i.1, (hN.arity_eq_three f).symm ▸ i.2⟩)) / 2))
  · exact Finset.prod_congr rfl fun f _ ↦ hnode f
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Finset.prod_pow_eq_pow_sum, hcount]
  rw [(regularTernary_spaBethePartitionSum hN hθ0 hθ1).2.2]
  have hratio : β / α = (2 - 2 * θ) / (2 + 6 * θ) := by
    simp only [α, β]
    have hsq : Real.sqrt 8 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hsq]
  rw [hratio]

/-- All-zero LCT configuration identity (Section V-C):
$$g_{\mathrm{LCT}}(\mathbf{0}) = Z_{\mathrm{B}}(\mathcal{N})
= \left(\frac{2 + 6\theta}{\sqrt{8}}\right)^m$$
for $1/5 \le \theta \le 1$. -/
theorem globalFun_lctNFG_zero {F E : Type*} [Fintype F] [Fintype E]
    {N : NormalFactorGraph F Empty E Bool} {θ : ℝ}
    (hN : IsRegularTernaryLogSupermodularNFG N θ) (hθ0 : 1 / 5 ≤ θ) (hθ1 : θ ≤ 1) :
    (lctNFG N).globalFun (fun _ ↦ false) =
      N.spaBethePartitionSum (uniformSPAMessage 1) := by
  classical
  have hzero : boolToZMod2Equiv E (fun _ ↦ false) = 0 := by
    funext e
    rfl
  have hmem : boolToZMod2Equiv E (fun _ ↦ false) ∈ lctCycleCode N := by
    rw [hzero]
    exact (lctCycleCode N).zero_mem
  rw [globalFun_lctNFG_of_mem_cycleCode hN hθ0 hθ1 hmem, hzero, hammingNorm_zero, pow_zero,
    mul_one]

/-- Decay rate bound in Section V-C: for $1/5 \le \theta \le 1$,
$$0 \le \frac{2 - 2\theta}{2 + 6\theta} \le \frac{1}{2}.$$ -/
theorem lct_ratio_bounds {θ : ℝ} (hθ0 : 1 / 5 ≤ θ) (hθ1 : θ ≤ 1) :
    0 ≤ (2 - 2 * θ) / (2 + 6 * θ) ∧ (2 - 2 * θ) / (2 + 6 * θ) ≤ 1 / 2 := by
  refine ⟨div_nonneg (by linarith) (by positivity), ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- Loop-series expansion of the partition sum in Section V-C:
for $1/5 \le \theta \le 1$ and a $(2,3)$-regular closed NFG $\mathcal{N}$,
$$Z(\mathcal{N}) = Z_{\mathrm{B}}(\mathcal{N}) \cdot \left(1 +
\sum_{c \in \mathcal{C}_{\mathrm{LCT}} \setminus \{0\}}
\left(\frac{2 - 2\theta}{2 + 6\theta}\right)^{w_{\mathrm{H}}(c)}\right).$$ -/
theorem partitionSum_eq_bethe_mul_cycleCodeSum {F E : Type*} [Fintype F] [Fintype E]
    [DecidableEq E] {N : NormalFactorGraph F Empty E Bool} {θ : ℝ}
    (hN : IsRegularTernaryLogSupermodularNFG N θ) (hθ0 : 1 / 5 ≤ θ) (hθ1 : θ ≤ 1) :
    N.partitionSum =
      N.spaBethePartitionSum (uniformSPAMessage 1) *
        (1 + ∑ c ∈ @Finset.filter (E → ZMod 2)
            (fun c ↦ c ∈ lctCycleCode N ∧ c ≠ 0) (Classical.decPred _) Finset.univ,
          ((2 - 2 * θ) / (2 + 6 * θ)) ^ hammingNorm c) := by
  set S : Finset (E → ZMod 2) := @Finset.filter (E → ZMod 2)
    (fun c ↦ c ∈ lctCycleCode N ∧ c ≠ 0) (Classical.decPred _) Finset.univ
  have : DecidablePred (fun c : E → ZMod 2 ↦ c ∈ lctCycleCode N) := Classical.decPred _
  let eCfg : NormalFactorGraph.Config Empty E Bool ≃ (E → ZMod 2) :=
    { toFun := fun a ↦ boolToZMod2Equiv E (fun e ↦ a (Sum.inr e))
      invFun := fun c e ↦ match e with
        | Sum.inl h => Empty.elim h
        | Sum.inr e => (boolToZMod2Equiv E).symm c e
      left_inv := fun a ↦ funext fun e ↦ by
        rcases e with h | e
        · exact Empty.elim h
        · exact congr_fun ((boolToZMod2Equiv E).left_inv _) e
      right_inv := fun c ↦ (boolToZMod2Equiv E).right_inv c }
  have h0_mem : (0 : E → ZMod 2) ∈ lctCycleCode N := (lctCycleCode N).zero_mem
  have hsum_eq : N.partitionSum =
      ∑ c ∈ Finset.univ.filter (fun c : E → ZMod 2 ↦ c ∈ lctCycleCode N),
        (lctNFG N).globalFun (eCfg.symm c) := by
    rw [← partitionSum_lctNFG N]
    simp only [NormalFactorGraph.partitionSum]
    rw [Fintype.sum_equiv eCfg _ (fun c ↦ (lctNFG N).globalFun (eCfg.symm c))
      (fun a ↦ by simp)]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    have heq_c : boolToZMod2Equiv E (fun e ↦ eCfg.symm c (Sum.inr e)) = c := by
      funext e
      simp [eCfg]
    by_cases hlt : θ < 1
    · by_contra hne
      have hmem := (globalFun_lctNFG_ne_zero_iff hN hθ0 hlt (eCfg.symm c)).mp hne
      rw [heq_c] at hmem
      exact hc hmem
    · have heq1 : θ = 1 := le_antisymm hθ1 (not_lt.mp hlt)
      subst heq1
      -- When θ = 1, `ternaryPotentialLCT 1 y` is nonzero only at `(false, false, false)`,
      -- so any `c ∉ lctCycleCode N` has some node with nonzero entry, giving `0`.
      have hnot_even : ¬ ∀ f : F, IsEvenTernaryTriple
          (fun i : Fin 3 ↦ N.localConfig (eCfg.symm c) f
            ⟨i.1, (hN.arity_eq_three f).symm ▸ i.2⟩) := by
        intro hev
        have hmem := (validLCTConfig_iff_mem_cycleCode hN (eCfg.symm c)).mp hev
        rw [heq_c] at hmem
        exact hc hmem
      push Not at hnot_even
      rcases hnot_even with ⟨f0, hf0⟩
      simp only [NormalFactorGraph.globalFun, lctNFG]
      refine Finset.prod_eq_zero (Finset.mem_univ f0) ?_
      have hfarity : N.arity f0 = 3 := hN.arity_eq_three f0
      let eIdx : Fin (N.arity f0) ≃ Fin 3 := finCongr hfarity
      have hpot : hadamardLCTPotential (N.potential f0) (N.localConfig (eCfg.symm c) f0) =
          ternaryPotentialLCT 1 (fun i : Fin 3 ↦
            N.localConfig (eCfg.symm c) f0 ⟨i.1, hfarity.symm ▸ i.2⟩) := by
        simp only [hadamardLCTPotential, hfarity]
        rw [← hadamardLCTPotential_ternary_eq]
        simp only [hadamardLCTPotential]
        congr 1
        refine Fintype.sum_equiv (Equiv.piCongrLeft' (fun _ ↦ Bool) eIdx) _ _ fun x ↦ ?_
        rw [hN.potential_eq f0 x]
        congr 1
        refine Fintype.prod_equiv eIdx _ _ fun i ↦ ?_
        simp [Equiv.piCongrLeft'_apply, eIdx]
      change hadamardLCTPotential (N.potential f0) (N.localConfig (eCfg.symm c) f0) = 0
      rw [hpot]
      set y : Fin 3 → Bool := fun i : Fin 3 ↦
        N.localConfig (eCfg.symm c) f0 ⟨i.1, hfarity.symm ▸ i.2⟩
      rcases hy0 : y 0 with _ | _ <;> rcases hy1 : y 1 with _ | _ <;>
        rcases hy2 : y 2 with _ | _ <;>
        simp_all [ternaryPotentialLCT, IsEvenTernaryTriple]
  rw [hsum_eq]
  have hsplit : (Finset.univ.filter fun c : E → ZMod 2 ↦ c ∈ lctCycleCode N) =
      insert 0 S := by
    ext c
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hc
      by_cases h0 : c = 0
      · exact Or.inl h0
      · exact Or.inr ⟨hc, h0⟩
    · rintro (rfl | ⟨hc, _⟩)
      · exact h0_mem
      · exact hc
  rw [hsplit, Finset.sum_insert (by simp [S])]
  have hzero_term : (lctNFG N).globalFun (eCfg.symm 0) =
      N.spaBethePartitionSum (uniformSPAMessage 1) := by
    have hmem : boolToZMod2Equiv E (fun e ↦ eCfg.symm 0 (Sum.inr e)) ∈ lctCycleCode N := by
      simp [eCfg, h0_mem]
    rw [globalFun_lctNFG_of_mem_cycleCode hN hθ0 hθ1 hmem]
    have hw : hammingNorm (boolToZMod2Equiv E (fun e ↦ eCfg.symm 0 (Sum.inr e))) = 0 := by
      have heq0 : boolToZMod2Equiv E (fun e ↦ eCfg.symm 0 (Sum.inr e)) = 0 := by
        funext e
        simp [eCfg]
      rw [heq0, hammingNorm_zero]
    rw [hw, pow_zero, mul_one]
  rw [hzero_term, mul_add, mul_one]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hc
  have heq_c : boolToZMod2Equiv E (fun e ↦ eCfg.symm c (Sum.inr e)) = c := by
    funext e
    simp [eCfg]
  have hmem : boolToZMod2Equiv E (fun e ↦ eCfg.symm c (Sum.inr e)) ∈ lctCycleCode N := by
    rw [heq_c]
    exact hc.1
  rw [globalFun_lctNFG_of_mem_cycleCode hN hθ0 hθ1 hmem, heq_c]

end RegularLCT

end Papers.arxiv_2509_19910
