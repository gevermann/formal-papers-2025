module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajasekhar Anguluri, Abdullah Al Maruf,
   "Mode Participation and Inter-Area-Observability Blocking Controllers for Power Networks",
   arXiv:2504.04023 (v1), https://arxiv.org/abs/2504.04023. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.Control.Controllability.Hautus
public import Papers.arxiv_2504_04023.ObservabilityBlocking

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Machine Power Network Blocking and Source Discrepancy Counterexamples

Formalizes the 16-machine, 68-bus, 160-state power network participation-blocking model
(Subsection V.B) of `arXiv:2504.04023v1`, constructs a concrete 160-state, 16-input interconnected
multi-machine non-vacuity witness, and provides compiling counterexamples for the two source
errata under standard Lean axioms.

## Main declarations

- `sixteenMachineStateEquiv`, `sixteenMachineStateEquiv_def`, `sixteenMachineStateEquiv_val`,
  `sixteenMachineStateEquiv_symm_pair`, `generatorStateBlock`, `generatorStateBlock_def`,
  `mem_generatorStateBlock_iff`, `generatorStateBlock_card`, `generatorStateBlock_ne_univ`,
  `generatorStateBlock_disjoint`.
- `sixteenMachine_alg1_dimension_bound`, `sixteenMachine_generator_blocking_redistribution`,
  `exists_sixteenMachine_blocking_witness`.
- `errata_participationMatrix_transpose_counterexample`, `errataCounterPlant`,
  `errataCounterPlant_def`, `errataRightModal`, `errataRightModal_def`, `errataModes`,
  `errataModes_def`, `errata_alg1_and_alg2_dimension_counterexample`.

## Source correspondence

Subsection V.B (`Case 2: 16 machine, 68 bus power system`, `main.tex` lines 512–536, Fig.
`\ref{fig:M4}`) of `main.tex` (`arXiv:2504.04023v1`), plus
counterexamples to Subsection II.B (`main.tex` line 306) and Subsections IV.A–IV.B (`main.tex`
lines 397 and 416).
-/

public section

namespace Papers.arxiv_2504_04023

open scoped Matrix

/-! ### 1. Sixteen-Machine, Sixty-Eight-Bus, 160-State Power Network Model -/

section SixteenMachine

/-- State grouping equivalence `Fin 16 × Fin 10 ≃ Fin 160` indexing the sixteen generators
(`g : Fin 16`) and ten local state variables per generator (`s : Fin 10`). -/
def sixteenMachineStateEquiv : Fin 16 × Fin 10 ≃ Fin 160 where
  toFun p := ⟨p.1.1 * 10 + p.2.1, by omega⟩
  invFun k := (⟨k.1 / 10, by omega⟩, ⟨k.1 % 10, by omega⟩)
  left_inv p := Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  right_inv k := Fin.ext (by dsimp; omega)

/-- Definitional unfolding lemma for `sixteenMachineStateEquiv`. -/
theorem sixteenMachineStateEquiv_def : sixteenMachineStateEquiv =
    { toFun := fun p : Fin 16 × Fin 10 ↦ ⟨p.1.1 * 10 + p.2.1, by omega⟩
      invFun := fun k : Fin 160 ↦ (⟨k.1 / 10, by omega⟩, ⟨k.1 % 10, by omega⟩)
      left_inv := fun p ↦ Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      right_inv := fun k ↦ Fin.ext (by dsimp; omega) } := by rfl

/-- Natural-number index evaluation of `sixteenMachineStateEquiv (g, s)`. -/
@[simp, grind =]
theorem sixteenMachineStateEquiv_val (g : Fin 16) (s : Fin 10) :
    (sixteenMachineStateEquiv (g, s) : ℕ) = g.1 * 10 + s.1 := by rfl

/-- Round-trip inverse evaluation of `sixteenMachineStateEquiv` on a grouped pair `(g, s)`. -/
theorem sixteenMachineStateEquiv_symm_pair (g : Fin 16) (s : Fin 10) :
    sixteenMachineStateEquiv.symm (sixteenMachineStateEquiv (g, s)) = (g, s) :=
  Equiv.symm_apply_apply sixteenMachineStateEquiv (g, s)

/-- Ten-element state index block `generatorStateBlock g : Finset (Fin 160)` comprising all ten
local state indices of generator `g : Fin 16`. -/
def generatorStateBlock (g : Fin 16) : Finset (Fin 160) :=
  Finset.univ.image (fun s : Fin 10 ↦ sixteenMachineStateEquiv (g, s))

/-- Definitional unfolding lemma for `generatorStateBlock`. -/
theorem generatorStateBlock_def (g : Fin 16) : generatorStateBlock g =
    Finset.univ.image (fun s : Fin 10 ↦ sixteenMachineStateEquiv (g, s)) := by rfl

/-- Membership characterization for `generatorStateBlock g`: a global state index `k : Fin 160`
belongs to `generatorStateBlock g` if and only if its generator index is `g`. -/
@[simp, grind =]
theorem mem_generatorStateBlock_iff (g : Fin 16) (k : Fin 160) :
    k ∈ generatorStateBlock g ↔ (sixteenMachineStateEquiv.symm k).1 = g := by
  rw [generatorStateBlock_def, Finset.mem_image]
  refine ⟨fun ⟨_, _, hs⟩ ↦ by rw [← hs, Equiv.symm_apply_apply], fun hk ↦
    ⟨(sixteenMachineStateEquiv.symm k).2, Finset.mem_univ _, by
      conv_rhs => rw [← Equiv.apply_symm_apply sixteenMachineStateEquiv k]
      rw [← hk]⟩⟩

/-- Every generator state block contains exactly `10` states. -/
@[simp, grind =]
theorem generatorStateBlock_card (g : Fin 16) : (generatorStateBlock g).card = 10 := by
  rw [generatorStateBlock_def, Finset.card_image_of_injective _
    (fun _ _ h ↦ (Prod.ext_iff.mp (sixteenMachineStateEquiv.injective h)).2), Finset.card_fin]

/-- Every generator state block is a proper subset of `Finset.univ` (`10 < 160`). -/
theorem generatorStateBlock_ne_univ (g : Fin 16) : generatorStateBlock g ≠ Finset.univ := by
  intro h; have hc := congrArg Finset.card h
  rw [generatorStateBlock_card, Finset.card_univ, Fintype.card_fin] at hc; omega

/-- Distinct generators have disjoint state index blocks. -/
theorem generatorStateBlock_disjoint {g₁ g₂ : Fin 16} (hne : g₁ ≠ g₂) :
    Disjoint (generatorStateBlock g₁) (generatorStateBlock g₂) := by
  rw [Finset.disjoint_left]; intro k hk₁ hk₂
  rw [mem_generatorStateBlock_iff] at hk₁ hk₂; exact hne (hk₁.symm.trans hk₂)

/-- Nullspace dimension bound for blocking all ten states of a single generator in the
sixteen-machine, sixteen-input power system (`10 + 2 ≤ 16`): `alg1_exists_nonzero_null_vec`
unconditionally guarantees a nontrivial null vector `h ≠ 0` for any generator's ten-state block.
-/
theorem sixteenMachine_alg1_dimension_bound :
    Fintype.card (Fin 10) + 2 ≤ Fintype.card (Fin 16) ∧
      ∀ (N₁ : Matrix (Fin 160) (Fin 16) ℂ) (g : Fin 16),
        ∃ h : Fin 16 → ℂ, h ≠ 0 ∧
          rowSelectSubmatrix N₁ (fun s : Fin 10 ↦ sixteenMachineStateEquiv (g, s)) *ᵥ h = 0 :=
  ⟨by decide, fun N₁ g ↦ alg1_exists_nonzero_null_vec N₁ _ (by decide)⟩

private theorem sum_compl_generatorStateBlock {M : Type*} [AddCommGroup M]
    (g₀ : Fin 16) (f : Fin 160 → M) :
    (∑ k ∈ Finset.univ \ generatorStateBlock g₀, f k) =
      ∑ g ∈ Finset.univ.erase g₀, ∑ s : Fin 10, f (sixteenMachineStateEquiv (g, s)) := by
  have htot : (∑ k : Fin 160, f k) =
      ∑ g : Fin 16, ∑ s : Fin 10, f (sixteenMachineStateEquiv (g, s)) := by
    rw [Fintype.sum_equiv sixteenMachineStateEquiv.symm _
      (fun p ↦ f (sixteenMachineStateEquiv p)) (fun x ↦ by simp)]
    exact Fintype.sum_prod_type _
  have hblock : (∑ k ∈ generatorStateBlock g₀, f k) =
      ∑ s : Fin 10, f (sixteenMachineStateEquiv (g₀, s)) := by
    rw [generatorStateBlock_def]
    exact Finset.sum_image
      (fun _ _ _ _ h ↦ (Prod.ext_iff.mp (sixteenMachineStateEquiv.injective h)).2)
  have hsplit₁ := Finset.sum_sdiff (Finset.subset_univ (generatorStateBlock g₀)) (f := f)
  have hsplit₂ := Finset.add_sum_erase Finset.univ
    (fun g : Fin 16 ↦ ∑ s : Fin 10, f (sixteenMachineStateEquiv (g, s))) (Finset.mem_univ g₀)
  rw [add_comm, hblock] at hsplit₁
  exact add_left_cancel (hsplit₁.trans (htot.trans hsplit₂.symm))

/-- Generator-level participation blocking and redistribution in the sixteen-machine,
sixty-eight-bus power system: when all ten states of generator `g₀` are blocked in conjugate
mode pair `(i, j)`, every state `k ∈ generatorStateBlock g₀` has zero closed-loop participation in
modes `i` and `j`, the remaining fifteen generators' closed-loop participation factors sum to
`1`, and at least one other generator `g₁ ≠ g₀` and local state `s : Fin 10` acquires nonzero
closed-loop participation in mode `i`. -/
theorem sixteenMachine_generator_blocking_redistribution {p : Type*} [Fintype p]
    (plant : SmallSignalPlant (Fin 160) (Fin 16) p) (g₀ : Fin 16)
    (V : Matrix (Fin 160) (Fin 160) ℂ) (modes : Fin 160 → ℂ)
    (hAV : plant.complexStateMat * V = V * Matrix.diagonal modes) (hVdet : IsUnit V.det)
    {i j : Fin 160} (hij : i ≠ j) (hmode : modes j = star (modes i))
    (N₁ : Matrix (Fin 160) (Fin 16) ℂ) (N₂ : Matrix (Fin 16) (Fin 16) ℂ)
    (hker : (plant.complexStateMat - modes i • 1) * N₁ + plant.complexInputMat * N₂ = 0)
    (h : Fin 16 → ℂ)
    (hnull : rowSelectSubmatrix N₁ (fun s : Fin 10 ↦ sixteenMachineStateEquiv (g₀, s)) *ᵥ h = 0)
    (hdet : IsUnit (surgicalRightModal V i j (alg1AssignedEigenvector N₁ h)).det)
    (σ : Equiv.Perm (Fin 160)) (hσ : ∀ k, σ (σ k) = k) (hσi : σ i = j) (hσj : σ j = i)
    (hV : ∀ k, k ≠ i → k ≠ j → V.col (σ k) = star (V.col k)) :
    let v_hat := alg1AssignedEigenvector N₁ h
    let z_hat := alg1AssignedInput N₂ h
    let V_hat := surgicalRightModal V i j v_hat
    let F_R := surgicalRealGain V_hat (surgicalInputMatrix (Fin 16) i j z_hat)
    ∃ M_cl : Matrix.ModalDecomposition (plant.closedLoop F_R).complexStateMat,
      M_cl.rightModal = V_hat ∧ M_cl.modes = modes ∧
      (∀ k ∈ generatorStateBlock g₀,
        modeParticipation M_cl k i = 0 ∧ modeParticipation M_cl k j = 0) ∧
      (∑ g ∈ Finset.univ.erase g₀, ∑ s : Fin 10,
        modeParticipation M_cl (sixteenMachineStateEquiv (g, s)) i = 1) ∧
      (∃ g₁ : Fin 16, g₁ ≠ g₀ ∧ ∃ s : Fin 10,
        modeParticipation M_cl (sixteenMachineStateEquiv (g₁, s)) i ≠ 0) := by
  intro v_hat z_hat V_hat F_R
  let rows : Fin 10 → Fin 160 := fun s ↦ sixteenMachineStateEquiv (g₀, s)
  have hAV' : plant.stateMat.map Complex.ofReal * V = V * Matrix.diagonal modes := by
    simpa [plant.complexStateMat_def] using hAV
  have hker' : (plant.stateMat.map Complex.ofReal - modes i • 1) * N₁ +
      (plant.inputMat.map Complex.ofReal) * N₂ = 0 := by
    simpa [plant.complexStateMat_def, plant.complexInputMat_def] using hker
  obtain ⟨_, _, _, _, hCL_R, _⟩ := alg1_closedLoop_eigenstructure plant.stateMat plant.inputMat V
    modes hAV' hVdet hij hmode N₁ N₂ hker' h hdet σ hσ hσi hσj hV
  have hmap : (plant.stateMat + plant.inputMat * F_R).map Complex.ofReal =
      (plant.closedLoop F_R).complexStateMat := by
    rw [SmallSignalPlant.complexStateMat_closedLoop, plant.complexStateMat_def,
      plant.complexInputMat_def]; ext r c; simp [Matrix.mul_apply]
  let M_cl := Matrix.ModalDecomposition.ofRightModal V_hat modes (hmap ▸ hCL_R) hdet
  have hMcl_R := Matrix.ModalDecomposition.ofRightModal_rightModal V_hat modes (hmap ▸ hCL_R) hdet
  have hMcl_L := Matrix.ModalDecomposition.ofRightModal_leftModal V_hat modes (hmap ▸ hCL_R) hdet
  have hMcl_M := Matrix.ModalDecomposition.ofRightModal_modes V_hat modes (hmap ▸ hCL_R) hdet
  obtain ⟨_, hpart⟩ := alg1_blocks_participation V i j N₁ rows h hnull hdet
  have hzero : ∀ k ∈ generatorStateBlock g₀,
      modeParticipation M_cl k i = 0 ∧ modeParticipation M_cl k j = 0 := fun k hk ↦ by
    rw [generatorStateBlock_def, Finset.mem_image] at hk; obtain ⟨s, _, rfl⟩ := hk
    rw [modeParticipation_def, modeParticipation_def, hMcl_R, hMcl_L]; exact hpart s
  obtain ⟨⟨hsum_compl, ⟨k₁, hk₁_mem, hk₁_ne⟩⟩, _⟩ := alg1_participation_redistribution V i j N₁
    rows h hnull hdet
    (by simpa [generatorStateBlock_def, rows] using generatorStateBlock_ne_univ g₀)
  have hsum_gen : (∑ g ∈ Finset.univ.erase g₀, ∑ s : Fin 10,
      modeParticipation M_cl (sixteenMachineStateEquiv (g, s)) i) = 1 := by
    rw [← sum_compl_generatorStateBlock g₀ (fun k ↦ modeParticipation M_cl k i)]
    simp_rw [modeParticipation_def]; rw [hMcl_R, hMcl_L, generatorStateBlock_def]; exact hsum_compl
  refine ⟨M_cl, hMcl_R, hMcl_M, hzero, hsum_gen, ?_⟩
  let p₁ := sixteenMachineStateEquiv.symm k₁
  refine ⟨p₁.1, fun hg ↦ hk₁_mem
    (by rw [← generatorStateBlock_def, mem_generatorStateBlock_iff]; exact hg), p₁.2, ?_⟩
  rw [show sixteenMachineStateEquiv (p₁.1, p₁.2) = k₁ from
    Equiv.apply_symm_apply sixteenMachineStateEquiv k₁, modeParticipation_def, hMcl_R, hMcl_L]
  exact hk₁_ne

end SixteenMachine

/-! ### 2. Concrete 160-State, 16-Input Interconnected Multi-Machine Witness -/

section SixteenMachineWitness

private def idx00 : Fin 160 := sixteenMachineStateEquiv (0, 0)
private def idx01 : Fin 160 := sixteenMachineStateEquiv (0, 1)
private def idx60 : Fin 160 := sixteenMachineStateEquiv (6, 0)
private def idx61 : Fin 160 := sixteenMachineStateEquiv (6, 1)

private def embed4 : Fin 4 → Fin 160
  | 0 => idx00 | 1 => idx01 | 2 => idx60 | 3 => idx61

private def slot4 (k : Fin 160) : Option (Fin 4) :=
  if k = idx00 then some 0 else if k = idx01 then some 1
  else if k = idx60 then some 2 else if k = idx61 then some 3 else none

private lemma embed4_injective : Function.Injective embed4 := by
  intro a b hab
  have hval := congrArg Fin.val hab
  fin_cases a <;> fin_cases b <;> simp_all [embed4, idx00, idx01, idx60, idx61]

private lemma slot4_embed4 (a : Fin 4) : slot4 (embed4 a) = some a := by
  fin_cases a <;> simp [slot4, embed4, idx00, idx01, idx60, idx61, Fin.ext_iff]

private lemma slot4_idx00 : slot4 idx00 = some 0 := slot4_embed4 0
private lemma slot4_idx01 : slot4 idx01 = some 1 := slot4_embed4 1
private lemma slot4_idx60 : slot4 idx60 = some 2 := slot4_embed4 2
private lemma slot4_idx61 : slot4 idx61 = some 3 := slot4_embed4 3

private lemma slot4_eq_some_iff (k : Fin 160) (a : Fin 4) : slot4 k = some a ↔ k = embed4 a := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ slot4_embed4 a⟩
  unfold slot4 at h; split_ifs at h with h0 h1 h2 h3 <;> cases h <;> assumption

private lemma slot4_eq_none_iff (k : Fin 160) : slot4 k = none ↔ ∀ a : Fin 4, k ≠ embed4 a := by
  refine ⟨fun h a ha ↦ ?_, fun ha ↦ ?_⟩
  · subst ha; rw [slot4_embed4] at h; cases h
  · unfold slot4; split_ifs with h0 h1 h2 h3
    exacts [(ha 0 h0).elim, (ha 1 h1).elim, (ha 2 h2).elim, (ha 3 h3).elim, rfl]

private lemma sum_fin160_eq_sum_fin4 {M : Type*} [AddCommMonoid M] (f : Fin 160 → M)
    (hf : ∀ k : Fin 160, slot4 k = none → f k = 0) :
    ∑ k : Fin 160, f k = ∑ a : Fin 4, f (embed4 a) := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image embed4))]
  · exact Finset.sum_image (fun _ _ _ _ hab ↦ embed4_injective hab)
  · exact fun _ _ hk ↦ hf _ ((slot4_eq_none_iff _).mpr fun a ha ↦
      hk (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha.symm⟩))

private noncomputable def mmModes4 : Fin 4 → ℂ
  | 0 => Complex.I | 1 => -Complex.I | 2 => 2 * Complex.I | 3 => -2 * Complex.I

private noncomputable def mmModes (k : Fin 160) : ℂ :=
  match slot4 k with
  | some a => mmModes4 a
  | none => -(((sixteenMachineStateEquiv.symm k).1.1 * 10 +
      (sixteenMachineStateEquiv.symm k).2.1 + 3 : ℕ) : ℂ)

private noncomputable def mmA4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 1, 0, 0], ![-5 / 2, 0, 3 / 2, 0], ![0, 0, 0, 1], ![3 / 2, 0, -5 / 2, 0]]

private noncomputable def mmA : Matrix (Fin 160) (Fin 160) ℝ :=
  Matrix.of fun r c ↦ match slot4 r, slot4 c with
    | some a, some b => mmA4 a b
    | none, none => if r = c then -(((sixteenMachineStateEquiv.symm r).1.1 * 10 +
        (sixteenMachineStateEquiv.symm r).2.1 + 3 : ℕ) : ℝ) else 0
    | _, _ => 0

private def mmB : Matrix (Fin 160) (Fin 16) ℝ :=
  Matrix.of fun r g ↦ if r = sixteenMachineStateEquiv (g, 1) then 1 else 0

private noncomputable def mmPlant : SmallSignalPlant (Fin 160) (Fin 16) (Fin 1) := ⟨mmA, mmB, 0⟩

private noncomputable def mmV4 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![![1, 1, 1, 1], ![Complex.I, -Complex.I, 2 * Complex.I, -2 * Complex.I],
    ![1, 1, -1, -1], ![Complex.I, -Complex.I, -2 * Complex.I, 2 * Complex.I]]

private noncomputable def mmV : Matrix (Fin 160) (Fin 160) ℂ :=
  Matrix.of fun r c ↦ match slot4 r, slot4 c with
    | some a, some b => mmV4 a b
    | none, none => if r = c then 1 else 0
    | _, _ => 0

private noncomputable def mmWOpen4 : Fin 4 → ℂ
  | 0 => 1 / 4 | 1 => -(Complex.I / 8) | 2 => -(1 / 4) | 3 => Complex.I / 8

private noncomputable def mmWOpen (k : Fin 160) : ℂ :=
  match slot4 k with | some a => mmWOpen4 a | none => 0

private noncomputable def mmVHat4 : Fin 4 → ℂ
  | 0 => 1 | 1 => 2 * Complex.I | _ => 0

private noncomputable def mmVHatVec (k : Fin 160) : ℂ :=
  match slot4 k with | some a => mmVHat4 a | none => 0

private noncomputable def mmN1 : Matrix (Fin 160) (Fin 16) ℂ :=
  Matrix.of fun r g ↦ if g = 0 then mmVHatVec r else 0

private noncomputable def mmN2 : Matrix (Fin 16) (Fin 16) ℂ :=
  Matrix.of fun r g ↦ if g = 0 ∧ (r = 0 ∨ r = 6) then -(3 / 2 : ℂ) else 0

private lemma mmModes_re_eq_zero_of_some {k : Fin 160} {a : Fin 4} (hk : slot4 k = some a) :
    (mmModes k).re = 0 := by rw [mmModes, hk]; fin_cases a <;> simp [mmModes4]

private lemma mmModes_re_neg_of_none {k : Fin 160} (hk : slot4 k = none) :
    (mmModes k).re = -(((sixteenMachineStateEquiv.symm k).1.1 * 10 +
      (sixteenMachineStateEquiv.symm k).2.1 + 3 : ℕ) : ℝ) ∧ (mmModes k).re < 0 := by
  rw [mmModes, hk]; refine ⟨by simp, ?_⟩
  simp only [Complex.neg_re, Complex.natCast_re, neg_lt_zero]; exact_mod_cast Nat.succ_pos _

private lemma mmModes_injective : Function.Injective mmModes := by
  intro k₁ k₂ h
  cases hs₁ : slot4 k₁ with
  | some a₁ =>
    cases hs₂ : slot4 k₂ with
    | some a₂ =>
      have him := congrArg Complex.im h; rw [mmModes, hs₁, mmModes, hs₂] at him
      have ha : a₁ = a₂ := by
        fin_cases a₁ <;> fin_cases a₂ <;> simp [mmModes4] at him ⊢ <;> norm_num at him
      rw [(slot4_eq_some_iff k₁ a₁).mp hs₁, (slot4_eq_some_iff k₂ a₂).mp hs₂, ha]
    | none =>
      exfalso; linarith [congrArg Complex.re h,
        mmModes_re_eq_zero_of_some hs₁, (mmModes_re_neg_of_none hs₂).2]
  | none =>
    cases hs₂ : slot4 k₂ with
    | some a₂ =>
      exfalso; linarith [congrArg Complex.re h,
        mmModes_re_eq_zero_of_some hs₂, (mmModes_re_neg_of_none hs₁).2]
    | none =>
      have hre := congrArg Complex.re h
      rw [(mmModes_re_neg_of_none hs₁).1, (mmModes_re_neg_of_none hs₂).1] at hre
      have hk : ∀ k : Fin 160, (sixteenMachineStateEquiv.symm k).1.1 * 10 +
          (sixteenMachineStateEquiv.symm k).2.1 = k.1 := fun k ↦ by
        have hv := sixteenMachineStateEquiv_val
          (sixteenMachineStateEquiv.symm k).1 (sixteenMachineStateEquiv.symm k).2
        rw [Prod.mk.eta, Equiv.apply_symm_apply] at hv; exact hv.symm
      have hnat := Nat.cast_inj (R := ℝ).mp (neg_inj.mp hre)
      have hk₁ := hk k₁; have hk₂ := hk k₂; exact Fin.ext (by omega)

private lemma mmPlant_mul_mmV :
    mmPlant.complexStateMat * mmV = mmV * Matrix.diagonal mmModes := by
  ext r c; rw [Matrix.mul_apply, Matrix.mul_diagonal]
  cases hr : slot4 r <;> cases hc : slot4 c
  · have hsingle : ∑ k : Fin 160, mmPlant.complexStateMat r k * mmV k c =
        mmPlant.complexStateMat r c * mmV c c := by
      refine Finset.sum_eq_single c (fun k _ hkc ↦ ?_) (fun h ↦ (h (Finset.mem_univ c)).elim)
      cases hk : slot4 k <;> simp [mmV, hc, hk, hkc]
    rw [hsingle]; by_cases hrc : r = c
    · subst hrc; simp [mmPlant, mmA, mmV, mmModes, hr]
    · simp [mmPlant, mmA, mmV, hr, hc, hrc]
  · rw [Finset.sum_eq_zero fun k _ ↦ by
      cases hk : slot4 k <;> simp [mmPlant, mmA, mmV, hr, hc, hk]]; simp [mmV, hr, hc]
  · rw [Finset.sum_eq_zero fun k _ ↦ by
      cases hk : slot4 k <;> simp [mmPlant, mmA, mmV, hr, hc, hk]]; simp [mmV, hr, hc]
  · rename_i a b
    have hsum : ∑ k : Fin 160, mmPlant.complexStateMat r k * mmV k c =
        ∑ d : Fin 4, (mmA4 a d : ℂ) * mmV4 d b := by
      rw [sum_fin160_eq_sum_fin4 _ fun k hk ↦ by simp [mmPlant, mmA, hr, hk]]
      exact Finset.sum_congr rfl fun d _ ↦ by simp [mmPlant, mmA, mmV, hr, hc, slot4_embed4]
    rw [hsum, mmV, mmModes]; simp only [Matrix.of_apply, hr, hc, Fin.sum_univ_four]
    fin_cases a <;> fin_cases b <;> simp [mmA4, mmV4, mmModes4, Complex.ext_iff] <;> norm_num

private lemma mmV_col_ne_zero (c : Fin 160) : mmV.col c ≠ 0 := by
  intro h0; cases hc : slot4 c with
  | some b =>
    have he := congr_fun h0 idx00
    simp only [Matrix.col_apply, mmV, Matrix.of_apply, slot4_idx00, hc, Pi.zero_apply] at he
    fin_cases b <;> simp [mmV4] at he
  | none => have he := congr_fun h0 c; simp [Matrix.col_apply, mmV, hc] at he

private lemma mmV_transpose_mulVec_mmWOpen : mmVᵀ *ᵥ mmWOpen = Pi.single idx60 1 := by
  ext c; rw [Matrix.mulVec, dotProduct]; simp only [Matrix.transpose_apply]
  cases hc : slot4 c with
  | none =>
    have hne : c ≠ idx60 := fun h ↦ by rw [h, slot4_idx60] at hc; cases hc
    rw [Finset.sum_eq_zero (fun r _ ↦ by cases hr : slot4 r <;> simp [mmV, mmWOpen, hc, hr]),
      Pi.single_eq_of_ne hne]
  | some b =>
    have hsum : ∑ r : Fin 160, mmV r c * mmWOpen r = ∑ a : Fin 4, mmV4 a b * mmWOpen4 a := by
      rw [sum_fin160_eq_sum_fin4 _ fun r hr ↦ by simp [mmWOpen, hr]]
      exact Finset.sum_congr rfl fun a _ ↦ by simp [mmV, mmWOpen, hc, slot4_embed4]
    rw [hsum, (slot4_eq_some_iff c b).mp hc, Fin.sum_univ_four]
    have he : ∀ (a : Fin 4), a ≠ 2 → embed4 a ≠ idx60 := fun _ h ↦ embed4_injective.ne h
    fin_cases b <;> simp [mmV4, mmWOpen4, he 0 (by decide), he 1 (by decide),
      show embed4 2 = idx60 from rfl, he 3 (by decide), Complex.ext_iff]
    all_goals norm_num

private lemma mm_hker :
    (mmPlant.complexStateMat - mmModes idx60 • 1) * mmN1 + mmPlant.complexInputMat * mmN2 = 0 := by
  have hmodes60 : mmModes idx60 = 2 * Complex.I := by rw [mmModes, slot4_idx60]; simp [mmModes4]
  ext r g; rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.zero_apply]
  by_cases hg : g = 0
  · subst hg
    have hsum1 : ∑ k : Fin 160, (mmPlant.complexStateMat - mmModes idx60 • 1) r k * mmN1 k 0 =
        ∑ a : Fin 4, (mmPlant.complexStateMat - (2 * Complex.I) • 1) r (embed4 a) * mmVHat4 a := by
      rw [hmodes60, sum_fin160_eq_sum_fin4 _ fun k hk ↦ by simp [mmN1, mmVHatVec, hk]]
      exact Finset.sum_congr rfl fun a _ ↦ by simp [mmN1, mmVHatVec, slot4_embed4]
    have hsum2 : ∑ m : Fin 16, mmPlant.complexInputMat r m * mmN2 m 0 =
        mmPlant.complexInputMat r 0 * -(3 / 2 : ℂ) +
          mmPlant.complexInputMat r 6 * -(3 / 2 : ℂ) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({0, 6} : Finset (Fin 16)))]
      · rw [Finset.sum_pair (by decide)]; simp [mmN2]
      · intro m _ hm
        simp [mmN2, show m ≠ 0 from fun h ↦ hm (by simp [h]),
          show m ≠ 6 from fun h ↦ hm (by simp [h])]
    have hb : ∀ (m : Fin 16) (a : Fin 4), embed4 a = sixteenMachineStateEquiv (m, 1) →
        mmPlant.complexInputMat r m = if r = embed4 a then 1 else 0 := fun m a ha ↦ by
      rw [SmallSignalPlant.complexInputMat_apply]; dsimp [mmPlant, mmB]
      rw [← ha]; split_ifs <;> simp
    rw [hsum1, hsum2, Fin.sum_univ_four, hb 0 1 rfl, hb 6 3 rfl]
    cases hr : slot4 r with
    | some a =>
      rw [(slot4_eq_some_iff r a).mp hr]
      have hA : ∀ b : Fin 4,
          (mmPlant.complexStateMat - (2 * Complex.I) • 1) (embed4 a) (embed4 b) =
            (mmA4 a b : ℂ) - if a = b then 2 * Complex.I else 0 := fun b ↦ by
        rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          SmallSignalPlant.complexStateMat_apply]
        simp only [embed4_injective.eq_iff]; dsimp [mmPlant, mmA]
        rw [slot4_embed4, slot4_embed4]; split_ifs <;> simp
      simp only [hA, embed4_injective.eq_iff]
      fin_cases a <;> simp [mmA4, mmVHat4, Complex.ext_iff]; norm_num
    | none =>
      have hne := (slot4_eq_none_iff r).mp hr
      have hA0 : ∀ b : Fin 4,
          (mmPlant.complexStateMat - (2 * Complex.I) • 1) r (embed4 b) = 0 := fun b ↦ by
        rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          SmallSignalPlant.complexStateMat_apply]
        simp [mmPlant, mmA, hr, slot4_embed4, hne b]
      simp [hA0, hne 1, hne 3]
  · simp [mmN1, mmN2, hg]

private lemma mm_hnull :
    rowSelectSubmatrix mmN1 (fun s : Fin 10 ↦ sixteenMachineStateEquiv (6, s)) *ᵥ
      Pi.single 0 1 = 0 := by
  ext s; simp only [Pi.zero_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single 0 (fun _ _ hg ↦ by simp [hg]) (fun h ↦ (h (Finset.mem_univ 0)).elim)]
  simp only [rowSelectSubmatrix_apply, mmN1, Matrix.of_apply, Pi.single_eq_same, mul_one, mmVHatVec]
  cases hs : slot4 (sixteenMachineStateEquiv (6, s)) with
  | none => rfl
  | some a =>
    have heq := congrArg Fin.val ((slot4_eq_some_iff _ a).mp hs)
    fin_cases a <;>
      [simp [embed4, idx00] at heq; (simp [embed4, idx01] at heq; omega); rfl; rfl]

private lemma vhat_embed4 (a b : Fin 4) :
    surgicalRightModal mmV idx60 idx61 mmVHatVec (embed4 a) (embed4 b) =
      if b = 2 then mmVHat4 a else if b = 3 then star (mmVHat4 a) else mmV4 a b := by
  rw [surgicalRightModal_apply, show idx60 = embed4 2 from rfl, show idx61 = embed4 3 from rfl]
  simp only [embed4_injective.eq_iff]
  split_ifs <;> simp [mmVHatVec, mmV, slot4_embed4]

private lemma mmVHat_isUnit_det :
    IsUnit
      (surgicalRightModal mmV idx60 idx61 (alg1AssignedEigenvector mmN1 (Pi.single 0 1))).det := by
  have hv : alg1AssignedEigenvector mmN1 (Pi.single 0 1) = mmVHatVec := by
    ext r; simp only [alg1AssignedEigenvector_apply, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single 0 (fun _ _ hg ↦ by simp [hg]) (fun h ↦ (h (Finset.mem_univ 0)).elim)]
    simp [mmN1]
  let V_hat := surgicalRightModal mmV idx60 idx61 mmVHatVec; rw [hv]
  refine (Matrix.isUnit_iff_isUnit_det V_hat).mp
    (Matrix.linearIndependent_col_iff_isUnit.mp (Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_))
  have hnone : ∀ r : Fin 160, slot4 r = none → c r = 0 := fun r hr ↦ by
    have hev := congr_fun hc r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Pi.zero_apply] at hev
    have hsingle : ∑ k : Fin 160, c k * V_hat r k = c r * V_hat r r := by
      refine Finset.sum_eq_single r (fun k _ hkr ↦ ?_) (fun h ↦ (h (Finset.mem_univ r)).elim)
      by_cases hk60 : k = idx60
      · subst hk60; simp [V_hat, mmVHatVec, hr]
      · by_cases hk61 : k = idx61
        · subst hk61; simp [V_hat, mmVHatVec, hr]
        · cases hk : slot4 k <;> simp [V_hat, mmV, hk60, hk61, hr, hk, hkr.symm]
    rw [hsingle] at hev
    simpa [V_hat, mmV, hr, show r ≠ idx60 from (slot4_eq_none_iff r).mp hr 2,
      show r ≠ idx61 from (slot4_eq_none_iff r).mp hr 3] using hev
  have h4 : ∀ a : Fin 4,
      c idx00 * V_hat (embed4 a) (embed4 0) + c idx01 * V_hat (embed4 a) (embed4 1) +
        c idx60 * V_hat (embed4 a) (embed4 2) + c idx61 * V_hat (embed4 a) (embed4 3) = 0 := by
    intro a; have hev := congr_fun hc (embed4 a)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Pi.zero_apply] at hev
    rw [sum_fin160_eq_sum_fin4 _ fun k hk ↦ by rw [hnone k hk, zero_mul], Fin.sum_univ_four] at hev
    simpa [embed4, add_assoc] using hev
  have eq2 := h4 2; have eq3 := h4 3
  simp only [V_hat, vhat_embed4, mmV4, mmVHat4, Matrix.of_apply, Fin.isValue] at eq2 eq3
  norm_num at eq2 eq3
  have hc00 : c idx00 = 0 := (mul_eq_zero.mp (by linear_combination eq3 + Complex.I * eq2 :
    2 * Complex.I * c idx00 = 0)).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  have hc01 : c idx01 = 0 := by linear_combination eq2 - hc00
  have eq0 := h4 0; have eq1 := h4 1
  simp only [V_hat, vhat_embed4, hc00, hc01, zero_mul, zero_add, mmVHat4] at eq0 eq1
  norm_num at eq0 eq1
  have hc60 : c idx60 = 0 := (mul_eq_zero.mp (by linear_combination eq1 + 2 * Complex.I * eq0 :
    4 * Complex.I * c idx60 = 0)).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  have hc61 : c idx61 = 0 := by linear_combination eq0 - hc60
  intro k; cases hk : slot4 k with
  | none => exact hnone k hk
  | some a => rw [(slot4_eq_some_iff k a).mp hk]; fin_cases a <;> assumption

private def mmSigma : Equiv.Perm (Fin 160) := Equiv.swap idx00 idx01 * Equiv.swap idx60 idx61

private lemma mmSigma_of_none {k : Fin 160} (hk : slot4 k = none) : mmSigma k = k := by
  have h := (slot4_eq_none_iff k).mp hk
  rw [mmSigma, Equiv.Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne (show k ≠ idx60 from h 2) (show k ≠ idx61 from h 3),
    Equiv.swap_apply_of_ne_of_ne (show k ≠ idx00 from h 0) (show k ≠ idx01 from h 1)]

private lemma mmSigma_embed4 (a : Fin 4) :
    mmSigma (embed4 a) = embed4 (match a with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2) := by
  have h02 : idx00 ≠ idx60 := embed4_injective.ne (by decide : (0 : Fin 4) ≠ 2)
  have h03 : idx00 ≠ idx61 := embed4_injective.ne (by decide : (0 : Fin 4) ≠ 3)
  have h12 : idx01 ≠ idx60 := embed4_injective.ne (by decide : (1 : Fin 4) ≠ 2)
  have h13 : idx01 ≠ idx61 := embed4_injective.ne (by decide : (1 : Fin 4) ≠ 3)
  rw [mmSigma, Equiv.Perm.mul_apply]; fin_cases a <;> dsimp [embed4]
  · rw [Equiv.swap_apply_of_ne_of_ne h02 h03, Equiv.swap_apply_left]
  · rw [Equiv.swap_apply_of_ne_of_ne h12 h13, Equiv.swap_apply_right]
  · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h03.symm h13.symm]
  · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]

private lemma mmSigma_involution (k : Fin 160) : mmSigma (mmSigma k) = k := by
  cases hk : slot4 k with
  | none => rw [mmSigma_of_none hk, mmSigma_of_none hk]
  | some a =>
    rw [(slot4_eq_some_iff k a).mp hk, mmSigma_embed4]; fin_cases a <;> exact mmSigma_embed4 _

private lemma mmV_conj_cols (k : Fin 160) (hk60 : k ≠ idx60) (hk61 : k ≠ idx61) :
    mmV.col (mmSigma k) = star (mmV.col k) := by
  cases hk : slot4 k with
  | none =>
    rw [mmSigma_of_none hk]; ext r
    simp only [Pi.star_apply, Matrix.col_apply, mmV, Matrix.of_apply, hk]
    cases hr : slot4 r with
    | none => by_cases h : r = k <;> simp [h]
    | some _ => simp
  | some a =>
    rw [(slot4_eq_some_iff k a).mp hk] at hk60 hk61 ⊢
    fin_cases a <;> [(dsimp; rw [mmSigma_embed4 0]); (dsimp; rw [mmSigma_embed4 1]);
      exact (hk60 rfl).elim; exact (hk61 rfl).elim]
    all_goals
      ext r; simp only [Pi.star_apply, Matrix.col_apply]
      cases hr : slot4 r with
      | none => simp [mmV, hr, slot4_embed4]
      | some b => fin_cases b <;> simp [mmV, hr, slot4_embed4, mmV4]

/-- Concrete 160-state, 16-input interconnected multi-machine non-vacuity witness for
`sixteenMachine_generator_blocking_redistribution`: exhibits a genuinely coupled 16-generator plant
with one actuator per generator, distinct complex eigenvalues (including conjugate local mode pair
$\pm 2i$ at states `(6, 0)` and `(6, 1)`), nonzero open-loop participation of machine `6`, and a
closed-loop real feedback gain eliminating all ten participation factors of machine `6` while
preserving the full spectrum and redistributing mode participation to other machines. -/
theorem exists_sixteenMachine_blocking_witness :
    ∃ (plant : SmallSignalPlant (Fin 160) (Fin 16) (Fin 1))
      (M_open : Matrix.ModalDecomposition plant.complexStateMat)
      (F_R : Matrix (Fin 16) (Fin 160) ℝ)
      (M_cl : Matrix.ModalDecomposition (plant.closedLoop F_R).complexStateMat),
      plant.stateMat (sixteenMachineStateEquiv (0, 1)) (sixteenMachineStateEquiv (6, 0)) ≠ 0 ∧
      (∀ g : Fin 16, plant.inputMat (sixteenMachineStateEquiv (g, 1)) g = 1) ∧
      Function.Injective M_open.modes ∧
      modeParticipation M_open
        (sixteenMachineStateEquiv (6, 0)) (sixteenMachineStateEquiv (6, 0)) ≠ 0 ∧
      M_cl.modes = M_open.modes ∧
      (∀ k ∈ generatorStateBlock 6,
        modeParticipation M_cl k (sixteenMachineStateEquiv (6, 0)) = 0 ∧
        modeParticipation M_cl k (sixteenMachineStateEquiv (6, 1)) = 0) ∧
      (∑ g ∈ Finset.univ.erase (6 : Fin 16), ∑ s : Fin 10,
        modeParticipation M_cl (sixteenMachineStateEquiv (g, s))
          (sixteenMachineStateEquiv (6, 0)) = 1) ∧
      (∃ g₁ : Fin 16, g₁ ≠ 6 ∧ ∃ s : Fin 10,
        modeParticipation M_cl (sixteenMachineStateEquiv (g₁, s))
          (sixteenMachineStateEquiv (6, 0)) ≠ 0) := by
  let M_open := Matrix.ModalDecomposition.ofDistinctModes mmV mmModes
    mmPlant_mul_mmV mmModes_injective mmV_col_ne_zero
  have hM_right := Matrix.ModalDecomposition.ofDistinctModes_rightModal mmV mmModes
    mmPlant_mul_mmV mmModes_injective mmV_col_ne_zero
  have hM_modes := Matrix.ModalDecomposition.ofDistinctModes_modes mmV mmModes
    mmPlant_mul_mmV mmModes_injective mmV_col_ne_zero
  have hW_col : M_open.leftModal.col idx60 = mmWOpen := by
    have hmul : M_open.leftModal * mmVᵀ = 1 := by
      have h := congrArg Matrix.transpose M_open.rightModal_mul_leftModal
      rwa [Matrix.transpose_mul, Matrix.transpose_one, hM_right] at h
    have hcol := congrArg (M_open.leftModal *ᵥ ·) mmV_transpose_mulVec_mmWOpen
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec] at hcol
    simpa [Matrix.mulVec_single, mul_one] using hcol.symm
  have hpart_open : modeParticipation M_open idx60 idx60 ≠ 0 := by
    have hleft := congr_fun hW_col idx60
    rw [Matrix.col_apply] at hleft
    rw [modeParticipation_apply, hM_right, hleft, mmWOpen, mmV, Matrix.of_apply, slot4_idx60]
    simp [mmWOpen4, mmV4]
  let h : Fin 16 → ℂ := Pi.single 0 1
  let F_R := surgicalRealGain (surgicalRightModal mmV idx60 idx61 (alg1AssignedEigenvector mmN1 h))
    (surgicalInputMatrix (Fin 16) idx60 idx61 (alg1AssignedInput mmN2 h))
  obtain ⟨M_cl, _, hmodes_cl, hzero, hsum, hred⟩ :=
    sixteenMachine_generator_blocking_redistribution mmPlant 6 mmV mmModes
      mmPlant_mul_mmV (hM_right ▸ M_open.isUnit_det_rightModal)
      (show idx60 ≠ idx61 from embed4_injective.ne (by decide : (2 : Fin 4) ≠ 3))
      (by rw [mmModes, slot4_idx61, mmModes, slot4_idx60]; simp [mmModes4])
      mmN1 mmN2 mm_hker h mm_hnull mmVHat_isUnit_det
      mmSigma mmSigma_involution (mmSigma_embed4 2) (mmSigma_embed4 3) mmV_conj_cols
  have hcoup : mmPlant.stateMat idx01 idx60 ≠ 0 := by
    dsimp [mmPlant]; rw [mmA, Matrix.of_apply, slot4_idx01, slot4_idx60]; simp [mmA4]
  exact ⟨mmPlant, M_open, F_R, M_cl, hcoup, fun g ↦ by simp [mmPlant, mmB],
    hM_modes ▸ mmModes_injective, hpart_open, hmodes_cl.trans hM_modes.symm, hzero, hsum, hred⟩

end SixteenMachineWitness

/-! ### 3. Compiling Counterexamples for Source Discrepancies -/

section ErrataCounterexamples

/-- Counterexample showing that $V \circ W^{\mathsf{T}}$ fails participation-factor column-sum
conservation when $W$ is not symmetric: on the $2 \times 2$ real rotation matrix
$A = \begin{bmatrix} 0 & -1 \\ 1 & 0 \end{bmatrix}$ with $W^{\mathsf{T}} V = I_2$, the column sum
of $V \circ W^{\mathsf{T}}$ in mode `0` equals $(1 - i)/2 \neq 1$, whereas
`Matrix.participationMatrix V W = V ⊙ W` satisfies $\sum_k (V \circ W)_{k, 0} = 1$. -/
theorem errata_participationMatrix_transpose_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1], ![1, 0]]
    let V : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![-Complex.I, Complex.I]]
    let W : Matrix (Fin 2) (Fin 2) ℂ :=
      (1 / 2 : ℂ) • Matrix.of ![![1, 1], ![Complex.I, -Complex.I]]
    let modes : Fin 2 → ℂ := ![Complex.I, -Complex.I]
    Wᵀ * V = 1 ∧ A.map Complex.ofReal * V = V * Matrix.diagonal modes ∧
      Wᵀ * A.map Complex.ofReal = Matrix.diagonal modes * Wᵀ ∧
      (∑ k : Fin 2, (V ⊙ Wᵀ) k 0) = (1 - Complex.I) / 2 ∧
      (∑ k : Fin 2, (V ⊙ Wᵀ) k 0) ≠ 1 ∧
      (∑ k : Fin 2, Matrix.participationMatrix V W k 0) = 1 := by
  intro A V W modes
  have hWV : Wᵀ * V = 1 := by
    ext j i; fin_cases j <;> fin_cases i <;>
      simp [V, W, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> norm_num
  have hbad_eq : (∑ k : Fin 2, (V ⊙ Wᵀ) k 0) = (1 - Complex.I) / 2 := by
    simp [V, W, Fin.sum_univ_two, Complex.ext_iff]; norm_num
  refine ⟨hWV, ?_, ?_, hbad_eq, fun h ↦ ?_, ?_⟩
  · ext j i; fin_cases j <;> fin_cases i <;>
      simp [A, V, modes, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two]
  · ext j i; fin_cases j <;> fin_cases i <;>
      simp [A, W, modes, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two, Complex.ext_iff]
  · rw [hbad_eq] at h; exact absurd (congrArg Complex.im h) (by simp)
  · simp_rw [Matrix.participationMatrix_apply]; exact Matrix.sum_participationFactor_col hWV 0

/-- Concrete $4$-state, $3$-input, $1$-output real plant `errataCounterPlant` with
$A = \mathrm{diag}\!\left(\begin{bmatrix} 0 & -1 \\ 1 & 0 \end{bmatrix}, 1, 2\right)$,
$B = \begin{bmatrix} 0 \\ I_3 \end{bmatrix}$, and $C = \begin{bmatrix} 1 & 0 & 0 & 0 \end{bmatrix}$.
-/
def errataCounterPlant : SmallSignalPlant (Fin 4) (Fin 3) (Fin 1) where
  stateMat := Matrix.of ![![0, -1, 0, 0], ![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 2]]
  inputMat := Matrix.of ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
  outputMat := Matrix.of ![![1, 0, 0, 0]]

/-- Definitional unfolding lemma for `errataCounterPlant`. -/
theorem errataCounterPlant_def : errataCounterPlant =
    ⟨Matrix.of ![![0, -1, 0, 0], ![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 2]],
     Matrix.of ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]],
     Matrix.of ![![1, 0, 0, 0]]⟩ := by rfl

/-- Right modal matrix $V_{\mathrm{err}} \in M_4(\mathbb{C})$ of `errataCounterPlant`. -/
def errataRightModal : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![![1, 1, 0, 0], ![-Complex.I, Complex.I, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

/-- Definitional unfolding lemma for `errataRightModal`. -/
theorem errataRightModal_def : errataRightModal =
    Matrix.of ![![1, 1, 0, 0], ![-Complex.I, Complex.I, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] := by
  rfl

/-- Four pairwise distinct eigenvalues `(i, -i, 1, 2)` of `errataCounterPlant`. -/
def errataModes : Fin 4 → ℂ := ![Complex.I, -Complex.I, 1, 2]

/-- Definitional unfolding lemma for `errataModes`. -/
theorem errataModes_def : errataModes = ![Complex.I, -Complex.I, 1, 2] := by rfl

/-- Joint counterexample to unguarded dimension sufficiency claims: `errataCounterPlant` is
completely Kalman controllable with injective input map `B.mulVec`, has four pairwise distinct
eigenvalues `(i, -i, 1, 2)` with nonsingular right modal matrix `errataRightModal`, and satisfies
both `1 + 2 ≤ 3` (single blocked state) and `rank(C) + 2 ≤ 3` (single output channel), yet every
assignable pair `(v_hat, z_hat)` at mode `0` (`λ = i`) satisfying `v_hat 0 = 0` or `C *ᵥ v_hat = 0`
automatically forces `v_hat 1 = 0`, `v_hat ∈ Matrix.unperturbedSpan errataRightModal 0 1`, and
`(surgicalRightModal errataRightModal 0 1 v_hat).det = 0`. -/
theorem errata_alg1_and_alg2_dimension_counterexample :
    Matrix.IsControllable errataCounterPlant.stateMat errataCounterPlant.inputMat ∧
      Function.Injective errataCounterPlant.inputMat.mulVec ∧
      Function.Injective errataModes ∧ IsUnit errataRightModal.det ∧
      errataCounterPlant.complexStateMat * errataRightModal =
        errataRightModal * Matrix.diagonal errataModes ∧
      Fintype.card (Fin 1) + 2 ≤ Fintype.card (Fin 3) ∧
      errataCounterPlant.complexOutputMat.rank + 2 ≤ Fintype.card (Fin 3) ∧
      ∀ (v_hat : Fin 4 → ℂ) (z_hat : Fin 3 → ℂ),
        assignabilityPencil errataCounterPlant.stateMat errataCounterPlant.inputMat Complex.I *ᵥ
          Sum.elim v_hat z_hat = 0 →
        (v_hat 0 = 0 ∨ errataCounterPlant.complexOutputMat *ᵥ v_hat = 0) →
        v_hat 1 = 0 ∧ v_hat ∈ Matrix.unperturbedSpan errataRightModal 0 1 ∧
          (surgicalRightModal errataRightModal 0 1 v_hat).det = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by decide, ?_, fun v_hat z_hat hker hor ↦ ?_⟩
  · rw [Matrix.isControllable_real_iff_pbh]; intro lam v hv hAv hBv
    have hB : ∀ j : Fin 3, v j.succ = 0 := fun j ↦ by
      have hj := congrFun hBv j
      fin_cases j <;> simpa [errataCounterPlant, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        using hj
    have hv1 : v 1 = 0 := hB 0; have hv2 : v 2 = 0 := hB 1; have hv3 : v 3 = 0 := hB 2
    have hv0 : v 0 = 0 := by simpa [errataCounterPlant, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, hv1] using congrFun hAv 1
    exact hv (funext fun i ↦ by fin_cases i <;> [exact hv0; exact hv1; exact hv2; exact hv3])
  · refine (injective_iff_map_eq_zero errataCounterPlant.inputMat.mulVecLin).mpr fun u hu ↦ by
      ext c; have hc := congrFun hu c.succ
      fin_cases c <;>
        simpa [errataCounterPlant, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hc
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [errataModes, Complex.ext_iff] at hij ⊢ <;> norm_num at hij
  · rw [show errataRightModal.det = 2 * Complex.I by
      simp [errataRightModal, Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three,
        Fin.sum_univ_two, Fin.succAbove]; ring]
    exact (mul_ne_zero (by norm_num) Complex.I_ne_zero).isUnit
  · ext r c; fin_cases r <;> fin_cases c <;> simp [errataCounterPlant, errataRightModal,
      errataModes, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_four]
  · have hle := errataCounterPlant.complexOutputMat.rank_le_card_height
    rw [Fintype.card_fin] at hle ⊢; omega
  · have hv0 : v_hat 0 = 0 := hor.elim id fun h ↦ by
      simpa [errataCounterPlant, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun h 0
    have hv1 : v_hat 1 = 0 := by
      have h0 := congrFun hker 0
      rw [assignabilityPencil_mulVec_elim, Pi.add_apply, Pi.zero_apply] at h0
      simpa [errataCounterPlant, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, hv0] using h0
    have hmem : v_hat ∈ Matrix.unperturbedSpan errataRightModal 0 1 := by
      rw [show v_hat = v_hat 2 • errataRightModal.col 2 + v_hat 3 • errataRightModal.col 3 from by
        ext r; fin_cases r <;> simp [hv0, hv1, errataRightModal, Matrix.col]]
      exact (Matrix.unperturbedSpan _ 0 1).add_mem
        ((Matrix.unperturbedSpan _ 0 1).smul_mem _ (Matrix.mem_unperturbedSpan_of_ne _
          (by decide) (by decide)))
        ((Matrix.unperturbedSpan _ 0 1).smul_mem _ (Matrix.mem_unperturbedSpan_of_ne _
          (by decide) (by decide)))
    refine ⟨hv1, hmem, ?_⟩
    rw [surgicalRightModal_def]
    refine Matrix.det_replacePairCols_eq_zero_of_le_unperturbedSpan errataRightModal 0 1 ?_
      (Matrix.unperturbedSpan errataRightModal 0 1) le_rfl hmem
    refine Matrix.star_mem_unperturbedSpan_of_perm errataRightModal (Equiv.swap (0 : Fin 4) 1)
      (Equiv.swap_apply_left 0 1) (Equiv.swap_apply_right 0 1) fun k hk0 hk1 ↦ ?_
    fin_cases k <;> [exact (hk0 rfl).elim; exact (hk1 rfl).elim;
      (dsimp; rw [show Equiv.swap (0 : Fin 4) 1 2 = 2 by decide]);
      (dsimp; rw [show Equiv.swap (0 : Fin 4) 1 3 = 3 by decide])]
    all_goals ext r; fin_cases r <;> simp [errataRightModal, Matrix.col]

end ErrataCounterexamples

end Papers.arxiv_2504_04023

end
