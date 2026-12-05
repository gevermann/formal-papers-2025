module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parker Kuklinski, Benjamin Rempfer, Kevin
   Obenland, Justin Elenewski, "A simpler Gaussian state-preparation", arXiv:2508.03987,
   https://arxiv.org/abs/2508.03987. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_03987.Gaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Dimensional Gaussian State-Preparation Circuits

Two-dimensional zero-covariance (`∑_{x,y} α^{x² + y²} |x⟩|y⟩`) and correlated
(`∑_{x,y} α^{x² + x y + y²} |x⟩|y⟩`) Gaussian state-preparation circuits from Section 6 and
Figure 12 of `arXiv:2508.03987` (`main.tex:324-330`).

## Main results

* `Papers.arxiv_2508_03987.twoDimUncorrelatedCircuit_isStatePreparation`: zero-covariance 2D
  Gaussian circuit with no entangling gates between the `|x⟩` and `|y⟩` registers (Figure 12 Top).
* `Papers.arxiv_2508_03987.twoDimCorrelatedCircuit_isStatePreparation`: correlated 2D Gaussian
  circuit adding `m²` cross-register doubly-controlled `B_{j+k}` gates (Figure 12 Bottom).
-/

public section

namespace Papers.arxiv_2508_03987

open Cslib.Quantum Finset

/-- Unnormalized 2D zero-covariance Gaussian `∑_{x, y=0}^{2^m-1} α^{x² + y²} |x⟩|y⟩` (Figure 12
Top, `main.tex:328`). -/
noncomputable def twoDimUncorrelatedUnnorm (m : ℕ) (α : ℝ) : Qubits (m + m) :=
  WithLp.toLp 2 fun z ↦
    ((α ^ (natOfBits (fun j : Fin m ↦ z (Fin.castAdd m j)) ^ 2 +
      natOfBits (fun j : Fin m ↦ z (Fin.natAdd m j)) ^ 2) : ℝ) : ℂ)

theorem twoDimUncorrelatedUnnorm_norm_sq_pos (m : ℕ) (α : ℝ) :
    0 < ‖twoDimUncorrelatedUnnorm m α‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨fun _ ↦ false, mem_univ _, ?_⟩
  simp [twoDimUncorrelatedUnnorm, natOfBits_all_false]

/-- Normalized 2D zero-covariance Gaussian state `∝ ∑_{x, y=0}^{2^m-1} α^{x² + y²} |x⟩|y⟩`. -/
noncomputable def twoDimUncorrelatedState (m : ℕ) (α : ℝ) : Qubits (m + m) :=
  ((‖twoDimUncorrelatedUnnorm m α‖⁻¹ : ℝ) : ℂ) • twoDimUncorrelatedUnnorm m α

theorem norm_twoDimUncorrelatedState (m : ℕ) (α : ℝ) : ‖twoDimUncorrelatedState m α‖ = 1 := by
  have hpos : 0 < ‖twoDimUncorrelatedUnnorm m α‖ := by
    nlinarith [twoDimUncorrelatedUnnorm_norm_sq_pos m α, norm_nonneg (twoDimUncorrelatedUnnorm m α)]
  rw [twoDimUncorrelatedState, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']

/-- Non-interacting 2D zero-covariance block-encoding specs (no cross-register gates between `|x⟩`
and `|y⟩`, Figure 12 Top, `main.tex:328`). -/
noncomputable def twoDimUncorrelatedSpecs (m : ℕ) (α : ℝ) :
    List (BlockGateSpec (halfGaussAncillas m + halfGaussAncillas m) (m + m)) :=
  let ax := halfGaussAncillas m
  let xSpecs : List (BlockGateSpec (ax + ax) (m + m)) :=
    (halfGaussWindowSpecs m α).map fun s ↦
      ⟨s.arity, s.ctrl.trans ⟨Fin.castAdd m, Fin.castAdd_injective m m⟩, s.gate,
        Fin.castAdd ax s.anc⟩
  let ySpecs : List (BlockGateSpec (ax + ax) (m + m)) :=
    (halfGaussWindowSpecs m α).map fun s ↦
      ⟨s.arity, s.ctrl.trans ⟨Fin.natAdd m, Fin.natAdd_injective m m⟩, s.gate, Fin.natAdd ax s.anc⟩
  xSpecs ++ ySpecs

/-- Full 2D zero-covariance Gaussian state-preparation circuit (Figure 12 Top, `main.tex:328`). -/
noncomputable def twoDimUncorrelatedCircuit (m : ℕ) (α : ℝ) :
    Circuit ((halfGaussAncillas m + halfGaussAncillas m) + (m + m)) :=
  dataHadamardLayer (halfGaussAncillas m + halfGaussAncillas m) (m + m) ++
    blockCircuit (twoDimUncorrelatedSpecs m α)

/-- Figure 12 Top (`main.tex:324-330`): for `|α| ≤ 1`, `twoDimUncorrelatedCircuit m α` prepares
the normalized 2D zero-covariance Gaussian `∝ ∑_{x,y=0}^{2^m-1} α^{x² + y²} |x⟩|y⟩` with no
entangling gates between the `|x⟩` and `|y⟩` registers. -/
theorem twoDimUncorrelatedCircuit_isStatePreparation (m : ℕ) {α : ℝ} (hα : |α| ≤ 1) :
    IsStatePreparation (a_c := 0) (a_p := halfGaussAncillas m + halfGaussAncillas m)
      (twoDimUncorrelatedCircuit m α)
      ((((Real.sqrt (2 ^ (m + m) : ℝ))⁻¹ * ‖twoDimUncorrelatedUnnorm m α‖ : ℝ) : ℂ))
      (twoDimUncorrelatedState m α) := by
  let ax := halfGaussAncillas m
  let a := ax + ax
  refine isStatePreparation_of_postselect (norm_twoDimUncorrelatedState m α)
    (fun y hy ↦ absurd (Subsingleton.elim _ _) hy) fun z ↦ ?_
  rw [joinRegister_zero_clean, twoDimUncorrelatedCircuit, Circuit.run, Circuit.eval_append]
  have hnd_anc : ((twoDimUncorrelatedSpecs m α).map BlockGateSpec.anc).Nodup := by
    unfold twoDimUncorrelatedSpecs
    rw [List.map_append, List.map_map, List.map_map]
    have hbase := halfGaussWindowSpecs_anc_nodup m α
    have h1 : (((halfGaussWindowSpecs m α).map BlockGateSpec.anc).map
        (fun u : Fin ax ↦ Fin.castAdd ax u)).Nodup :=
      hbase.map (Fin.castAdd_injective ax ax)
    have h2 : (((halfGaussWindowSpecs m α).map BlockGateSpec.anc).map
        (fun u : Fin ax ↦ Fin.natAdd ax u)).Nodup :=
      hbase.map (Fin.natAdd_injective ax ax)
    rw [List.map_map] at h1 h2
    refine List.nodup_append.mpr ⟨h1, h2, ?_⟩
    intro u hu1 v hv2 heq
    simp only [List.mem_map] at hu1 hv2
    rcases hu1 with ⟨s1, _, rfl⟩
    rcases hv2 with ⟨s2, _, rfl⟩
    have := congrArg Fin.val heq; dsimp at this; omega
  have hzero_had : ∀ s ∈ twoDimUncorrelatedSpecs m α, ∀ w : Fin (a + (m + m)) → Bool,
      w (Fin.castAdd (m + m) s.anc) = true →
      ((dataHadamardLayer a (m + m)).run (fun _ ↦ false)).ofLp w = 0 := by
    intro s _ w hw
    have hnf : ¬∀ i : Fin a, w (Fin.castAdd (m + m) i) = false := by
      push Not; exact ⟨s.anc, by simp [hw]⟩
    rw [dataHadamardLayer_run]
    simp only [eq_false hnf, ↓reduceIte]
  have hz_anc : ∀ s ∈ twoDimUncorrelatedSpecs m α,
      (Fin.append (fun _ : Fin a ↦ false) z) (Fin.castAdd (m + m) s.anc) = false :=
    fun s _ ↦ Fin.append_left _ _ s.anc
  change ((blockCircuit (twoDimUncorrelatedSpecs m α)).eval
      ((dataHadamardLayer a (m + m)).run (fun _ ↦ false))).ofLp
      (Fin.append (fun _ : Fin a ↦ false) z) = _
  rw [eval_blockCircuit_of_fresh_ancillas _ hnd_anc _ hzero_had _ hz_anc]
  have hall : ∀ i : Fin a,
      (Fin.append (fun _ : Fin a ↦ false) z) (Fin.castAdd (m + m) i) = false :=
    fun i ↦ Fin.append_left _ _ i
  rw [dataHadamardLayer_run]
  simp only [eq_true hall, ↓reduceIte]
  set xBits : Fin m → Bool := fun j ↦ z (Fin.castAdd m j)
  set yBits : Fin m → Bool := fun j ↦ z (Fin.natAdd m j)
  have hprod_all : ((twoDimUncorrelatedSpecs m α).map fun s ↦
      if ∀ i : Fin s.arity,
        (Fin.append (fun _ : Fin a ↦ false) z) (Fin.natAdd a (s.ctrl i)) = true then
        (s.gate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) (fun _ ↦ false)
      else 1).prod =
      ((α ^ (natOfBits xBits ^ 2 + natOfBits yBits ^ 2) : ℝ) : ℂ) := by
    unfold twoDimUncorrelatedSpecs
    rw [List.map_append, List.prod_append, List.map_map, List.map_map]
    dsimp only [Function.comp_def]
    have h1 : (((halfGaussWindowSpecs m α).map fun s ↦
        if ∀ i : Fin s.arity,
          (Fin.append (fun _ : Fin a ↦ false) z)
            (Fin.natAdd a ((s.ctrl.trans ⟨Fin.castAdd m, Fin.castAdd_injective m m⟩) i)) = true
        then (s.gate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) (fun _ ↦ false)
        else 1).prod) =
        ((α ^ (natOfBits xBits ^ 2) : ℝ) : ℂ) := by
      simpa [Fin.append_right, xBits] using halfGaussWindowSpecs_prod_eq m hα xBits
    have h2 : (((halfGaussWindowSpecs m α).map fun s ↦
        if ∀ i : Fin s.arity,
          (Fin.append (fun _ : Fin a ↦ false) z)
            (Fin.natAdd a ((s.ctrl.trans ⟨Fin.natAdd m, Fin.natAdd_injective m m⟩) i)) = true
        then (s.gate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) (fun _ ↦ false)
        else 1).prod) =
        ((α ^ (natOfBits yBits ^ 2) : ℝ) : ℂ) := by
      simpa [Fin.append_right, yBits] using halfGaussWindowSpecs_prod_eq m hα yBits
    change _ * _ = _
    rw [h1, h2]
    norm_cast
    rw [← pow_add]
  rw [hprod_all]
  have hnorm_pos : 0 < ‖twoDimUncorrelatedUnnorm m α‖ := by
    nlinarith [twoDimUncorrelatedUnnorm_norm_sq_pos m α, norm_nonneg (twoDimUncorrelatedUnnorm m α)]
  have hcancel :
      (‖twoDimUncorrelatedUnnorm m α‖ : ℂ) * ((‖twoDimUncorrelatedUnnorm m α‖⁻¹ : ℝ) : ℂ) = 1 := by
    exact_mod_cast mul_inv_cancel₀ hnorm_pos.ne'
  have happ : (twoDimUncorrelatedUnnorm m α).ofLp z =
      ((α ^ (natOfBits xBits ^ 2 + natOfBits yBits ^ 2) : ℝ) : ℂ) := rfl
  simp only [twoDimUncorrelatedState, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, happ]
  calc ((α ^ (natOfBits xBits ^ 2 + natOfBits yBits ^ 2) : ℝ) : ℂ) *
          (((Real.sqrt (2 ^ (m + m) : ℝ))⁻¹ : ℝ) : ℂ)
      = (((Real.sqrt (2 ^ (m + m) : ℝ))⁻¹ : ℝ) : ℂ) *
          ((‖twoDimUncorrelatedUnnorm m α‖ : ℂ) * ((‖twoDimUncorrelatedUnnorm m α‖⁻¹ : ℝ) : ℂ)) *
          ((α ^ (natOfBits xBits ^ 2 + natOfBits yBits ^ 2) : ℝ) : ℂ) := by
        rw [hcancel, mul_one]; ring
    _ = _ := by ring

/-- Unnormalized 2D correlated Gaussian `∑_{x, y=0}^{2^m-1} α^{x² + x y + y²} |x⟩|y⟩` (Figure 12
Bottom, `main.tex:328`). -/
noncomputable def twoDimCorrelatedUnnorm (m : ℕ) (α : ℝ) : Qubits (m + m) :=
  WithLp.toLp 2 fun z ↦
    ((α ^ (natOfBits (fun j : Fin m ↦ z (Fin.castAdd m j)) ^ 2 +
      natOfBits (fun j : Fin m ↦ z (Fin.castAdd m j)) *
        natOfBits (fun j : Fin m ↦ z (Fin.natAdd m j)) +
      natOfBits (fun j : Fin m ↦ z (Fin.natAdd m j)) ^ 2) : ℝ) : ℂ)

theorem twoDimCorrelatedUnnorm_norm_sq_pos (m : ℕ) (α : ℝ) :
    0 < ‖twoDimCorrelatedUnnorm m α‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨fun _ ↦ false, mem_univ _, ?_⟩
  simp [twoDimCorrelatedUnnorm, natOfBits_all_false]

/-- Normalized 2D correlated Gaussian state `∝ ∑_{x, y=0}^{2^m-1} α^{x² + x y + y²} |x⟩|y⟩`. -/
noncomputable def twoDimCorrelatedState (m : ℕ) (α : ℝ) : Qubits (m + m) :=
  ((‖twoDimCorrelatedUnnorm m α‖⁻¹ : ℝ) : ℂ) • twoDimCorrelatedUnnorm m α

theorem norm_twoDimCorrelatedState (m : ℕ) (α : ℝ) : ‖twoDimCorrelatedState m α‖ = 1 := by
  have hpos : 0 < ‖twoDimCorrelatedUnnorm m α‖ := by
    nlinarith [twoDimCorrelatedUnnorm_norm_sq_pos m α, norm_nonneg (twoDimCorrelatedUnnorm m α)]
  rw [twoDimCorrelatedState, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']

/-- Number of persistent ancillas for the 2D correlated Gaussian circuit: two half-Gaussian
windows plus `m * m` cross-register doubly-controlled `B_{j+k}` gates. -/
def twoDimCorrAncillas (m : ℕ) : ℕ :=
  halfGaussAncillas m + halfGaussAncillas m + m * m

/-- Block-encoding gate specifications for the 2D correlated Gaussian `α^{x² + x y + y²}`
(Figure 12 Bottom, `main.tex:328`). -/
noncomputable def twoDimCorrelatedSpecs (m : ℕ) (α : ℝ) :
    List (BlockGateSpec (twoDimCorrAncillas m) (m + m)) :=
  let ax := halfGaussAncillas m
  let xSpecs : List (BlockGateSpec (twoDimCorrAncillas m) (m + m)) :=
    (halfGaussWindowSpecs m α).map fun s ↦
      ⟨s.arity, s.ctrl.trans ⟨Fin.castAdd m, Fin.castAdd_injective m m⟩, s.gate,
        Fin.castAdd (m * m) (Fin.castAdd ax s.anc)⟩
  let ySpecs : List (BlockGateSpec (twoDimCorrAncillas m) (m + m)) :=
    (halfGaussWindowSpecs m α).map fun s ↦
      ⟨s.arity, s.ctrl.trans ⟨Fin.natAdd m, Fin.natAdd_injective m m⟩, s.gate,
        Fin.castAdd (m * m) (Fin.natAdd ax s.anc)⟩
  let crossSpecs : List (BlockGateSpec (twoDimCorrAncillas m) (m + m)) :=
    (List.finRange (m * m)).map fun (idx : Fin (m * m)) ↦
      let p : Fin m × Fin m := finProdFinEquiv.symm idx
      have hne : Fin.castAdd m p.1 ≠ Fin.natAdd m p.2 := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      ⟨2, wire2 (Fin.castAdd m p.1) (Fin.natAdd m p.2) hne, bGate α (p.1.1 + p.2.1),
        Fin.natAdd (ax + ax) idx⟩
  xSpecs ++ ySpecs ++ crossSpecs

/-- Full 2D correlated Gaussian state-preparation circuit (Figure 12 Bottom, `main.tex:328`). -/
noncomputable def twoDimCorrelatedCircuit (m : ℕ) (α : ℝ) :
    Circuit (twoDimCorrAncillas m + (m + m)) :=
  dataHadamardLayer (twoDimCorrAncillas m) (m + m) ++
    blockCircuit (twoDimCorrelatedSpecs m α)

/-- Figure 12 Bottom (`main.tex:324-330`): for `|α| ≤ 1`, `twoDimCorrelatedCircuit m α` prepares
the normalized 2D correlated Gaussian `∝ ∑_{x,y=0}^{2^m-1} α^{x² + x y + y²} |x⟩|y⟩` using
cross-register doubly-controlled `B_{j+k}` gates. -/
theorem twoDimCorrelatedCircuit_isStatePreparation (m : ℕ) {α : ℝ} (hα : |α| ≤ 1) :
    IsStatePreparation (a_c := 0) (a_p := twoDimCorrAncillas m)
      (twoDimCorrelatedCircuit m α)
      ((((Real.sqrt (2 ^ (m + m) : ℝ))⁻¹ * ‖twoDimCorrelatedUnnorm m α‖ : ℝ) : ℂ))
      (twoDimCorrelatedState m α) := by
  let a := twoDimCorrAncillas m
  let ax := halfGaussAncillas m
  refine isStatePreparation_of_postselect (norm_twoDimCorrelatedState m α)
    (fun y hy ↦ absurd (Subsingleton.elim _ _) hy) fun z ↦ ?_
  rw [joinRegister_zero_clean, twoDimCorrelatedCircuit, Circuit.run, Circuit.eval_append]
  have hnd_anc : ((twoDimCorrelatedSpecs m α).map BlockGateSpec.anc).Nodup := by
    unfold twoDimCorrelatedSpecs
    rw [List.map_append, List.map_append, List.map_map, List.map_map, List.map_map]
    have hbase := halfGaussWindowSpecs_anc_nodup m α
    have h1 : (((halfGaussWindowSpecs m α).map BlockGateSpec.anc).map
        (fun u : Fin ax ↦ Fin.castAdd (m * m) (Fin.castAdd ax u))).Nodup :=
      hbase.map (fun u v huv ↦ Fin.castAdd_injective ax ax (Fin.castAdd_injective _ _ huv))
    have h2 : (((halfGaussWindowSpecs m α).map BlockGateSpec.anc).map
        (fun u : Fin ax ↦ Fin.castAdd (m * m) (Fin.natAdd ax u))).Nodup :=
      hbase.map (fun u v huv ↦ Fin.natAdd_injective ax ax (Fin.castAdd_injective _ _ huv))
    have h3 : ((List.finRange (m * m)).map (fun idx ↦ Fin.natAdd (ax + ax) idx)).Nodup :=
      (List.nodup_finRange _).map (Fin.natAdd_injective _ _)
    rw [List.map_map] at h1 h2
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨h1, h2, ?_⟩, h3, ?_⟩
    · intro u hu1 v hv2 heq
      simp only [List.mem_map] at hu1 hv2
      rcases hu1 with ⟨s1, _, rfl⟩
      rcases hv2 with ⟨s2, _, rfl⟩
      have := congrArg Fin.val heq; dsimp at this; omega
    · intro u hu1 v hv2 heq
      simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and] at hu1 hv2
      rcases hv2 with ⟨idx, rfl⟩
      rcases hu1 with ⟨s1, _, rfl⟩ | ⟨s2, _, rfl⟩ <;>
        (have := congrArg Fin.val heq; dsimp at this; omega)
  have hzero_had : ∀ s ∈ twoDimCorrelatedSpecs m α, ∀ w : Fin (a + (m + m)) → Bool,
      w (Fin.castAdd (m + m) s.anc) = true →
      ((dataHadamardLayer a (m + m)).run (fun _ ↦ false)).ofLp w = 0 := by
    intro s _ w hw
    have hnf : ¬∀ i : Fin a, w (Fin.castAdd (m + m) i) = false := by
      push Not; exact ⟨s.anc, by simp [hw]⟩
    rw [dataHadamardLayer_run]
    simp only [eq_false hnf, ↓reduceIte]
  have hz_anc : ∀ s ∈ twoDimCorrelatedSpecs m α,
      (Fin.append (fun _ : Fin a ↦ false) z) (Fin.castAdd (m + m) s.anc) = false :=
    fun s _ ↦ Fin.append_left _ _ s.anc
  change ((blockCircuit (twoDimCorrelatedSpecs m α)).eval
      ((dataHadamardLayer a (m + m)).run (fun _ ↦ false))).ofLp
      (Fin.append (fun _ : Fin a ↦ false) z) = _
  rw [eval_blockCircuit_of_fresh_ancillas _ hnd_anc _ hzero_had _ hz_anc]
  have hall : ∀ i : Fin a,
      (Fin.append (fun _ : Fin a ↦ false) z) (Fin.castAdd (m + m) i) = false :=
    fun i ↦ Fin.append_left _ _ i
  rw [dataHadamardLayer_run]
  simp only [eq_true hall, ↓reduceIte]
  set xBits : Fin m → Bool := fun j ↦ z (Fin.castAdd m j)
  set yBits : Fin m → Bool := fun j ↦ z (Fin.natAdd m j)
  have hprod_all : ((twoDimCorrelatedSpecs m α).map fun s ↦
      if ∀ i : Fin s.arity,
        (Fin.append (fun _ : Fin a ↦ false) z) (Fin.natAdd a (s.ctrl i)) = true then
        (s.gate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) (fun _ ↦ false)
      else 1).prod =
      ((α ^ (natOfBits xBits ^ 2 + natOfBits xBits * natOfBits yBits + natOfBits yBits ^ 2) :
        ℝ) : ℂ) := by
    unfold twoDimCorrelatedSpecs
    rw [List.map_append, List.map_append, List.prod_append, List.prod_append,
      List.map_map, List.map_map]
    dsimp only [Function.comp_def]
    have hx_part : (((halfGaussWindowSpecs m α).map fun s ↦
        if ∀ i : Fin s.arity,
          (Fin.append (fun _ : Fin a ↦ false) z)
            (Fin.natAdd a ((s.ctrl.trans ⟨Fin.castAdd m, Fin.castAdd_injective m m⟩) i)) = true
        then (s.gate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) (fun _ ↦ false)
        else 1).prod) =
        ((α ^ (natOfBits xBits ^ 2) : ℝ) : ℂ) := by
      simpa [Fin.append_right, xBits] using halfGaussWindowSpecs_prod_eq m hα xBits
    have hy_part : (((halfGaussWindowSpecs m α).map fun s ↦
        if ∀ i : Fin s.arity,
          (Fin.append (fun _ : Fin a ↦ false) z)
            (Fin.natAdd a ((s.ctrl.trans ⟨Fin.natAdd m, Fin.natAdd_injective m m⟩) i)) = true
        then (s.gate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) (fun _ ↦ false)
        else 1).prod) =
        ((α ^ (natOfBits yBits ^ 2) : ℝ) : ℂ) := by
      simpa [Fin.append_right, yBits] using halfGaussWindowSpecs_prod_eq m hα yBits
    have hcross_part : (((List.finRange (m * m)).map fun (idx : Fin (m * m)) ↦
        let p : Fin m × Fin m := finProdFinEquiv.symm idx
        let hne : Fin.castAdd m p.1 ≠ Fin.natAdd m p.2 := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        ({ arity := 2, ctrl := wire2 (Fin.castAdd m p.1) (Fin.natAdd m p.2) hne,
           gate := bGate α (p.1.1 + p.2.1), anc := Fin.natAdd (ax + ax) idx } :
          BlockGateSpec a (m + m))).map fun s ↦
        if ∀ i : Fin s.arity,
          (Fin.append (fun _ : Fin a ↦ false) z) (Fin.natAdd a (s.ctrl i)) = true then
          (s.gate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) (fun _ ↦ false)
        else 1).prod = ((α ^ (natOfBits xBits * natOfBits yBits) : ℝ) : ℂ) := by
      rw [List.map_map, ← Fin.prod_univ_def]
      simp only [Function.comp_apply]
      have hterm : ∀ idx : Fin (m * m),
          (if ∀ i : Fin 2, (Fin.append (fun _ : Fin a ↦ false) z)
              (Fin.natAdd a (wire2 (Fin.castAdd m (finProdFinEquiv.symm idx).1)
                (Fin.natAdd m (finProdFinEquiv.symm idx).2) (by
                  intro h; have := congrArg Fin.val h; dsimp at this; omega) i)) = true then
            (bGate α ((finProdFinEquiv.symm idx).1.1 + (finProdFinEquiv.symm idx).2.1) :
              Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) (fun _ ↦ false)
          else 1) =
          ((α ^ (2 ^ ((finProdFinEquiv.symm idx).1.1 + (finProdFinEquiv.symm idx).2.1) *
            (bitNat (xBits (finProdFinEquiv.symm idx).1) *
              bitNat (yBits (finProdFinEquiv.symm idx).2))) : ℝ) : ℂ) := by
        intro idx
        set p := finProdFinEquiv.symm idx
        have hne_p : Fin.castAdd m p.1 ≠ Fin.natAdd m p.2 := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have hcond : (∀ i : Fin 2, (Fin.append (fun _ : Fin a ↦ false) z)
            (Fin.natAdd a (wire2 (Fin.castAdd m p.1) (Fin.natAdd m p.2) hne_p i)) = true) ↔
            (xBits p.1 = true ∧ yBits p.2 = true) := by
          simp only [Fin.forall_fin_two, Fin.isValue, wire2_zero, wire2_one,
            Fin.append_right, xBits, yBits]
        rw [bGate_apply hα, if_congr hcond rfl rfl]
        cases xBits p.1 <;> cases yBits p.2 <;> simp
      simp_rw [hterm]
      rw [Fintype.prod_equiv finProdFinEquiv.symm _
        (fun p : Fin m × Fin m ↦ ((α ^ (2 ^ (p.1.1 + p.2.1) *
          (bitNat (xBits p.1) * bitNat (yBits p.2))) : ℝ) : ℂ)) (fun _ ↦ rfl)]
      rw [Fintype.prod_prod_type]
      norm_cast
      have hxy : natOfBits xBits * natOfBits yBits =
          ∑ j : Fin m, ∑ k : Fin m, 2 ^ (j.1 + k.1) * (bitNat (xBits j) * bitNat (yBits k)) := by
        rw [natOfBits_eq_sum, natOfBits_eq_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        rw [pow_add]; ring
      rw [hxy]
      simp_rw [Finset.prod_pow_eq_pow_sum]
    change (_ * _) * _ = _
    rw [hx_part, hy_part, hcross_part]
    norm_cast
    rw [← pow_add, ← pow_add]
    congr 1; ring
  rw [hprod_all]
  have hnorm_pos : 0 < ‖twoDimCorrelatedUnnorm m α‖ := by
    nlinarith [twoDimCorrelatedUnnorm_norm_sq_pos m α, norm_nonneg (twoDimCorrelatedUnnorm m α)]
  have hcancel :
      (‖twoDimCorrelatedUnnorm m α‖ : ℂ) * ((‖twoDimCorrelatedUnnorm m α‖⁻¹ : ℝ) : ℂ) = 1 := by
    exact_mod_cast mul_inv_cancel₀ hnorm_pos.ne'
  have happ : (twoDimCorrelatedUnnorm m α).ofLp z =
      ((α ^ (natOfBits xBits ^ 2 + natOfBits xBits * natOfBits yBits + natOfBits yBits ^ 2) :
        ℝ) : ℂ) := rfl
  simp only [twoDimCorrelatedState, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, happ]
  calc ((α ^ (natOfBits xBits ^ 2 + natOfBits xBits * natOfBits yBits + natOfBits yBits ^ 2) :
            ℝ) : ℂ) *
          (((Real.sqrt (2 ^ (m + m) : ℝ))⁻¹ : ℝ) : ℂ)
      = (((Real.sqrt (2 ^ (m + m) : ℝ))⁻¹ : ℝ) : ℂ) *
          ((‖twoDimCorrelatedUnnorm m α‖ : ℂ) * ((‖twoDimCorrelatedUnnorm m α‖⁻¹ : ℝ) : ℂ)) *
          ((α ^ (natOfBits xBits ^ 2 + natOfBits xBits * natOfBits yBits + natOfBits yBits ^ 2) :
            ℝ) : ℂ) := by
        rw [hcancel, mul_one]; ring
    _ = _ := by ring

end Papers.arxiv_2508_03987
