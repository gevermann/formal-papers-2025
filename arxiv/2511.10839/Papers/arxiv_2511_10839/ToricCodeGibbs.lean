module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan H. C. Shum, Angela Capel, "Efficient
   quantum Gibbs sampling of stabilizer codes using hybrid computation", arXiv:2511.10839,
   https://arxiv.org/abs/2511.10839. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10839.ToricCodeDecoupling
public import Papers.arxiv_2511_10839.GridParitySampler
public import Papers.arxiv_2511_10839.EmbedMatrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 2D Toric Code Ground State, Two-Ising-Loop Equivalence, and Local Gibbs Sampling (Section 4)

This module completes Section 4 (`main.tex:66-71, 238-291`) for the `L × L` 2D Toric Code (`L ≥ 2`):
1. `toricXGridEmbed L hL` and `toricZGridEmbed L hL`: torus-local (`gridManhattanDist ≤ 1` →
   `toricDist ≤ 2`) embeddings of `Fin L × Fin L` onto `toricSX L ∪ {toricAncilla1 L hL}` and
   `toricTStar L ∪ {toricAncilla2 L hL}`, partitioning `ToricQubit L`.
2. `toricZeroLogical_props`: `(toricWCircuit L).adjoint` (`depth ≤ 54 * L + 1`, `toricDist ≤ 2`)
   prepares a `+1` simultaneous eigenstate `|00_L⟩` of every star `A_u` and plaquette `B_p`.
3. `toric_equiv_two_isingLoops`: composing `toricWCircuit L` with two parallel embedded
   `blellochSuffixXor (L * L)` circuits conjugates `toricHamiltonian L` to the sum of two disjoint
   `L²`-qubit classical Ising loops `isingLoop (L * L)` (`main.tex:66-68, 285-291`).
4. **Theorem 2 (`toric_code_local_gibbs_sampling`, `main.tex:69-71`)**: for every `L ≥ 2` and
   every inverse temperature `β : ℝ`, `toricGibbsPreCircuit L hL β` (`depth ≤ 4 * L - 3`,
   `toricDist ≤ 2`), one simultaneous computational-basis measurement, and
   `(toricWCircuit L).adjoint` (`depth ≤ 54 * L + 1`, `toricDist ≤ 2`) prepare the exact thermal
   Gibbs state `gibbsDensity (toricHamiltonian L) β`.

## Main definitions

* `Papers.arxiv_2511_10839.toricXGridEmbed`, `toricZGridEmbed`: torus-local `L × L` grid
  embeddings partitioning `ToricQubit L`.
* `Papers.arxiv_2511_10839.toricGibbsPreCircuit`: torus-local `O(L)`-depth pre-processing
  circuit for Theorem 2.
* `Papers.arxiv_2511_10839.toricToTwoIsingLoopsCircuit`: circuit mapping `toricHamiltonian L`
  to two uncoupled `L²`-qubit Ising loops.

## Main results

* `Papers.arxiv_2511_10839.toricZeroLogical_props`: ground-state (`|00_L⟩`) preparation.
* `Papers.arxiv_2511_10839.toric_equiv_two_isingLoops`: unitary equivalence to two `L²`-qubit
  Ising loops.
* `Papers.arxiv_2511_10839.toric_code_local_gibbs_sampling`: Theorem 2 (exact torus-local
  `O(L)`-depth hybrid quantum Gibbs sampling of the 2D Toric Code for all `L ≥ 2`, `β : ℝ`).
-/

public section

namespace Papers.arxiv_2511_10839

open Matrix Finset Cslib.Quantum Cslib.BitString

section DisjointProductSampling

/-- Matrix product of two embedded matrices whose ranges partition `Q` factors pointwise. -/
theorem embedMatrix_mul_embedMatrix_of_partition {Q₁ Q₂ Q : Type*} [Fintype Q] [DecidableEq Q]
    (φ₁ : Q₁ ↪ Q) (φ₂ : Q₂ ↪ Q)
    (hdisj : ∀ i : Q₁, ∀ j : Q₂, φ₁ i ≠ φ₂ j)
    (hcover : ∀ q : Q, (∃ i : Q₁, φ₁ i = q) ∨ (∃ j : Q₂, φ₂ j = q))
    (A : Matrix (Q₁ → Bool) (Q₁ → Bool) ℂ) (B : Matrix (Q₂ → Bool) (Q₂ → Bool) ℂ)
    (y x : Q → Bool) :
    (embedMatrix φ₂ B * embedMatrix φ₁ A) y x =
      A (y ∘ φ₁) (x ∘ φ₁) * B (y ∘ φ₂) (x ∘ φ₂) := by
  classical
  rw [Matrix.mul_apply]
  let w₀ : Q → Bool := spliceBits φ₁ x (y ∘ φ₁)
  have hw₀_not2 : ∀ q : Q, (∀ j : Q₂, φ₂ j ≠ q) → y q = w₀ q := by
    intro q hq
    rcases hcover q with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · simp only [w₀, spliceBits_apply_range]; rfl
    · exact absurd rfl (hq j)
  have hw₀_not1 : ∀ q : Q, (∀ i : Q₁, φ₁ i ≠ q) → w₀ q = x q :=
    fun q hq ↦ spliceBits_apply_not_range φ₁ x (y ∘ φ₁) hq
  have hw₀_comp1 : w₀ ∘ φ₁ = y ∘ φ₁ := spliceBits_comp φ₁ x (y ∘ φ₁)
  have hw₀_comp2 : w₀ ∘ φ₂ = x ∘ φ₂ := funext fun j ↦
    spliceBits_apply_not_range φ₁ x (y ∘ φ₁) fun i ↦ hdisj i j
  rw [Finset.sum_eq_single w₀
    (fun w _ hw ↦ by
      rw [embedMatrix_apply, embedMatrix_apply]
      by_cases h1 : ∀ q : Q, (∀ i : Q₁, φ₁ i ≠ q) → w q = x q
      · have h2 : ¬ ∀ q : Q, (∀ j : Q₂, φ₂ j ≠ q) → y q = w q := by
          intro h2; apply hw; funext q
          rcases hcover q with ⟨i, rfl⟩ | ⟨j, rfl⟩
          · rw [← h2 (φ₁ i) (fun j h ↦ hdisj i j h.symm)]
            exact (congr_fun hw₀_comp1 i).symm
          · rw [h1 (φ₂ j) (fun i ↦ hdisj i j)]
            exact (congr_fun hw₀_comp2 j).symm
        rw [ite_eq_right_of_eq_false _ _ (eq_false h2), zero_mul]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), mul_zero])
    (by simp)]
  rw [embedMatrix_apply, embedMatrix_apply,
    ite_eq_left_of_eq_true _ _ (eq_true hw₀_not2),
    ite_eq_left_of_eq_true _ _ (eq_true hw₀_not1),
    hw₀_comp1, hw₀_comp2, mul_comm]

/-- Embedded matrices on the two halves of a 2-way partition of `Q` commute. -/
theorem commute_embedMatrix_of_partition {Q₁ Q₂ Q : Type*} [Fintype Q] [DecidableEq Q]
    (φ₁ : Q₁ ↪ Q) (φ₂ : Q₂ ↪ Q)
    (hdisj : ∀ i : Q₁, ∀ j : Q₂, φ₁ i ≠ φ₂ j)
    (hcover : ∀ q : Q, (∃ i : Q₁, φ₁ i = q) ∨ (∃ j : Q₂, φ₂ j = q))
    (A : Matrix (Q₁ → Bool) (Q₁ → Bool) ℂ) (B : Matrix (Q₂ → Bool) (Q₂ → Bool) ℂ) :
    Commute (embedMatrix φ₁ A) (embedMatrix φ₂ B) := by
  ext y x
  rw [embedMatrix_mul_embedMatrix_of_partition φ₂ φ₁ (fun j i h ↦ hdisj i j h.symm)
      (fun q ↦ (hcover q).symm) B A,
    embedMatrix_mul_embedMatrix_of_partition φ₁ φ₂ hdisj hcover A B, mul_comm]

private theorem zeroState_unitaryEquiv_apply {R : Type*} [Fintype R] [DecidableEq R]
    (C : LayeredCircuit R) (u : R → Bool) :
    (unitaryEquiv C.unitary (zeroState R)).ofLp u = C.matrix u (fun _ ↦ false) := by
  rw [unitaryEquiv_apply_ofLp, LayeredCircuit.coe_unitary]
  rw [Finset.sum_eq_single (fun _ ↦ false)
    (fun x _ hx ↦ by rw [zeroState_apply, ite_eq_right_of_eq_false _ _ (eq_false hx), mul_zero])
    (by simp)]
  rw [zeroState_apply, ite_eq_left_of_eq_true _ _ (eq_true rfl), mul_one]

variable {Q₁ Q₂ Q : Type*} [Fintype Q₁] [DecidableEq Q₁]
  [Fintype Q₂] [DecidableEq Q₂] [Fintype Q] [DecidableEq Q]

/-- Matrix product of two embedded circuits whose ranges partition `Q` factors pointwise. -/
theorem embed_mul_embed_apply_of_partition (φ₁ : Q₁ ↪ Q) (φ₂ : Q₂ ↪ Q)
    (hdisj : ∀ i : Q₁, ∀ j : Q₂, φ₁ i ≠ φ₂ j)
    (hcover : ∀ q : Q, (∃ i : Q₁, φ₁ i = q) ∨ (∃ j : Q₂, φ₂ j = q))
    (C₁ : LayeredCircuit Q₁) (C₂ : LayeredCircuit Q₂) (y x : Q → Bool) :
    ((LayeredCircuit.embed φ₂ C₂).matrix * (LayeredCircuit.embed φ₁ C₁).matrix) y x =
      C₁.matrix (y ∘ φ₁) (x ∘ φ₁) * C₂.matrix (y ∘ φ₂) (x ∘ φ₂) := by
  rw [LayeredCircuit.embed_matrix_eq_embedMatrix, LayeredCircuit.embed_matrix_eq_embedMatrix]
  exact embedMatrix_mul_embedMatrix_of_partition φ₁ φ₂ hdisj hcover C₁.matrix C₂.matrix y x

/-- Applying `zipLayers (embed φ₁ C₁) (embed φ₂ C₂)` to `zeroState Q` produces the exact product
of amplitudes on the two disjoint partitions. -/
theorem zipLayers_embed_apply_zeroState (φ₁ : Q₁ ↪ Q) (φ₂ : Q₂ ↪ Q)
    (hdisj : ∀ i : Q₁, ∀ j : Q₂, φ₁ i ≠ φ₂ j)
    (hcover : ∀ q : Q, (∃ i : Q₁, φ₁ i = q) ∨ (∃ j : Q₂, φ₂ j = q))
    (C₁ : LayeredCircuit Q₁) (C₂ : LayeredCircuit Q₂) (y : Q → Bool) :
    (unitaryEquiv
      (zipLayers (LayeredCircuit.embed φ₁ C₁) (LayeredCircuit.embed φ₂ C₂)).unitary
      (zeroState Q)).ofLp y =
      (unitaryEquiv C₁.unitary (zeroState Q₁)).ofLp (y ∘ φ₁) *
      (unitaryEquiv C₂.unitary (zeroState Q₂)).ofLp (y ∘ φ₂) := by
  have hsupp := disjoint_support_embed φ₁ φ₂ hdisj C₁ C₂
  rw [zeroState_unitaryEquiv_apply, zeroState_unitaryEquiv_apply, zeroState_unitaryEquiv_apply,
    matrix_zipLayers_of_disjoint hsupp, embed_mul_embed_apply_of_partition φ₁ φ₂ hdisj hcover]
  rfl

/-- Equivalence `(Q → Bool) ≃ (Q₁ → Bool) × (Q₂ → Bool)` induced by a 2-way partition `(φ₁, φ₂)`. -/
noncomputable def bitsEquivOfPartition (φ₁ : Q₁ ↪ Q) (φ₂ : Q₂ ↪ Q)
    (hdisj : ∀ i : Q₁, ∀ j : Q₂, φ₁ i ≠ φ₂ j)
    (hcover : ∀ q : Q, (∃ i : Q₁, φ₁ i = q) ∨ (∃ j : Q₂, φ₂ j = q)) :
    (Q → Bool) ≃ (Q₁ → Bool) × (Q₂ → Bool) where
  toFun x := (x ∘ φ₁, x ∘ φ₂)
  invFun p := fun q ↦ by
    classical
    exact if h : ∃ i : Q₁, φ₁ i = q then p.1 h.choose
      else if h2 : ∃ j : Q₂, φ₂ j = q then p.2 h2.choose else false
  left_inv x := by
    classical
    funext q
    rcases hcover q with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · have hex : ∃ i' : Q₁, φ₁ i' = φ₁ i := ⟨i, rfl⟩
      simp only [dite_eq_left hex, Function.comp_apply]
      exact congr_arg x (congr_arg φ₁ (φ₁.injective hex.choose_spec))
    · have hne : ¬ ∃ i : Q₁, φ₁ i = φ₂ j := fun ⟨i, hi⟩ ↦ hdisj i j hi
      have hex : ∃ j' : Q₂, φ₂ j' = φ₂ j := ⟨j, rfl⟩
      simp only [dite_eq_right hne, dite_eq_left hex, Function.comp_apply]
      exact congr_arg x (congr_arg φ₂ (φ₂.injective hex.choose_spec))
  right_inv p := by
    classical
    refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
    · have hex : ∃ i' : Q₁, φ₁ i' = φ₁ i := ⟨i, rfl⟩
      simp only [Function.comp_apply, dite_eq_left hex]
      exact congr_arg p.1 (φ₁.injective hex.choose_spec)
    · have hne : ¬ ∃ i : Q₁, φ₁ i = φ₂ j := fun ⟨i, hi⟩ ↦ hdisj i j hi
      have hex : ∃ j' : Q₂, φ₂ j' = φ₂ j := ⟨j, rfl⟩
      simp only [Function.comp_apply, dite_eq_right hne, dite_eq_left hex]
      exact congr_arg p.2 (φ₂.injective hex.choose_spec)

/-- Partition function of an additive energy across a 2-way partition factors as a product. -/
theorem sum_exp_add_of_partition (φ₁ : Q₁ ↪ Q) (φ₂ : Q₂ ↪ Q)
    (hdisj : ∀ i : Q₁, ∀ j : Q₂, φ₁ i ≠ φ₂ j)
    (hcover : ∀ q : Q, (∃ i : Q₁, φ₁ i = q) ∨ (∃ j : Q₂, φ₂ j = q))
    (E₁ : (Q₁ → Bool) → ℝ) (E₂ : (Q₂ → Bool) → ℝ) (β : ℝ) :
    (∑ x : Q → Bool, Real.exp (-β * (E₁ (x ∘ φ₁) + E₂ (x ∘ φ₂)))) =
      (∑ u : Q₁ → Bool, Real.exp (-β * E₁ u)) *
      (∑ v : Q₂ → Bool, Real.exp (-β * E₂ v)) := by
  let e := bitsEquivOfPartition φ₁ φ₂ hdisj hcover
  rw [Fintype.sum_equiv e (fun x ↦ Real.exp (-β * (E₁ (x ∘ φ₁) + E₂ (x ∘ φ₂))))
    (fun p ↦ Real.exp (-β * (E₁ p.1 + E₂ p.2))) (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type]
  simp_rw [mul_add, Real.exp_add, ← Finset.mul_sum, ← Finset.sum_mul]

/-- Pullback identity for `parityCheckEnergy` along an embedding `φ : Q₁ ↪ Q`. -/
theorem parityCheckEnergy_image_eq (φ : Q₁ ↪ Q) (S₁ : Finset Q₁) (x : Q → Bool) :
    parityCheckEnergy (S₁.map φ) x = parityCheckEnergy S₁ (x ∘ φ) := by
  rw [parityCheckEnergy_eq, parityCheckEnergy_eq, maskOfFinset_dotProduct,
    maskOfFinset_dotProduct, Finset.sum_map, Finset.sum_map]
  rfl

end DisjointProductSampling

section ToricGroundStateAndGridEmbeddings

/-- Ground-state (`|00_L⟩`) preparation for the `L × L` 2D Toric Code (`L ≥ 2`,
`main.tex:255-285`): `(toricWCircuit L).adjoint` is valid, has depth `≤ 54 * L + 1` and torus
locality `toricDist ≤ 2`, and maps `zeroState (ToricQubit L)` to a simultaneous `+1` eigenstate
of every star `A_u` and every plaquette `B_p`. -/
theorem toricZeroLogical_props {L : ℕ} (hL : 2 ≤ L) :
    IsValidLayeredCircuit (toricWCircuit L).adjoint ∧
    (toricWCircuit L).adjoint.depth ≤ 54 * L + 1 ∧
    IsLocalLayeredCircuit toricDist 2 (toricWCircuit L).adjoint ∧
    (∀ u : Fin L × Fin L,
      pauliXPow (toricAMask u) *ᵥ
          ((toricWCircuit L).adjoint.matrix *ᵥ (zeroState (ToricQubit L)).ofLp) =
        (toricWCircuit L).adjoint.matrix *ᵥ (zeroState (ToricQubit L)).ofLp) ∧
    (∀ p : Fin L × Fin L,
      pauliZPow (toricBMask p) *ᵥ
          ((toricWCircuit L).adjoint.matrix *ᵥ (zeroState (ToricQubit L)).ofLp) =
        (toricWCircuit L).adjoint.matrix *ᵥ (zeroState (ToricQubit L)).ofLp) := by
  obtain ⟨hvW, hdW, hlW, hconj⟩ := toricWCircuit_conj_hamiltonian hL
  refine ⟨hvW.adjoint, by rw [LayeredCircuit.depth_adjoint]; exact hdW, hlW.adjoint, ?_⟩
  let W := (toricWCircuit L).matrix
  let ψv : (ToricQubit L → Bool) → ℂ := Wᴴ *ᵥ (zeroState (ToricQubit L)).ofLp
  have hAdjMat : (toricWCircuit L).adjoint.matrix = Wᴴ := LayeredCircuit.matrix_adjoint _
  have hU := (toricWCircuit L).matrix_mem_unitaryGroup
  have hUHU : Wᴴ * W = 1 := by
    simpa [W, star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  have hcardSX : (toricSX L).card = L * L - 1 := by
    have hbij : (toricSX L).card = ((Finset.univ : Finset (Fin L × Fin L)).erase
        (⟨0, by omega⟩, ⟨0, by omega⟩)).card := by
      refine Finset.card_bij (fun q hq ↦ (exists_primalEdge_eq hL hq).choose)
        (fun q hq ↦ Finset.mem_erase.mpr ⟨mt (primalDepth_eq_zero_iff hL _).mpr
          (exists_primalEdge_eq hL hq).choose_spec.1, Finset.mem_univ _⟩)
        (fun q₁ hq₁ q₂ hq₂ heq ↦ by
          rw [← (exists_primalEdge_eq hL hq₁).choose_spec.2,
            ← (exists_primalEdge_eq hL hq₂).choose_spec.2, heq])
        (fun u hu ↦ by
          have hmem := primalEdge_mem_toricSX hL
            (mt (primalDepth_eq_zero_iff hL u).mp (Finset.mem_erase.mp hu).1)
          exact ⟨primalEdge u, hmem,
            primalEdge_injOn hL (exists_primalEdge_eq hL hmem).choose_spec.1
              (mt (primalDepth_eq_zero_iff hL u).mp (Finset.mem_erase.mp hu).1)
              (exists_primalEdge_eq hL hmem).choose_spec.2⟩)
    rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin]
  have hcardTStar : (toricTStar L).card = L * L - 1 := by
    have hbij : (toricTStar L).card = ((Finset.univ : Finset (Fin L × Fin L)).erase
        (⟨0, by omega⟩, ⟨L / 2, by omega⟩)).card := by
      refine Finset.card_bij (fun q hq ↦ (exists_dualEdge_eq hL hq).choose)
        (fun q hq ↦ Finset.mem_erase.mpr ⟨mt (dualDepth_eq_zero_iff hL _).mpr
          (exists_dualEdge_eq hL hq).choose_spec.1, Finset.mem_univ _⟩)
        (fun q₁ hq₁ q₂ hq₂ heq ↦ by
          rw [← (exists_dualEdge_eq hL hq₁).choose_spec.2,
            ← (exists_dualEdge_eq hL hq₂).choose_spec.2, heq])
        (fun p hp ↦ by
          have hmem := dualEdge_mem_toricTStar hL
            (mt (dualDepth_eq_zero_iff hL p).mp (Finset.mem_erase.mp hp).1)
          exact ⟨dualEdge p, hmem,
            dualEdge_injOn hL (exists_dualEdge_eq hL hmem).choose_spec.1
              (mt (dualDepth_eq_zero_iff hL p).mp (Finset.mem_erase.mp hp).1)
              (exists_dualEdge_eq hL hmem).choose_spec.2⟩)
    rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin]
  have hPC_zero : ∀ S : Finset (ToricQubit L),
      parityCheckHam S *ᵥ (zeroState (ToricQubit L)).ofLp =
        (-(S.card + 1 : ℂ)) • (zeroState (ToricQubit L)).ofLp := by
    intro S; ext x
    rw [parityCheckHam_eq_diagonal, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul,
      zeroState_apply]
    by_cases hx : x = fun _ ↦ false
    · subst hx
      simp only [↓reduceIte, mul_one, parityCheckEnergy_eq]
      have hdot0 : maskOfFinset S ⬝ᵥ (fun _ ↦ false) = false := by
        change maskOfFinset S ⬝ᵥ 0 = 0; exact dotProduct_zero _
      rw [hdot0, signVal_false]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      push_cast; ring
    · simp [hx]
  have hLsq : 1 ≤ L * L := by nlinarith
  have hEig : toricHamiltonian L *ᵥ ψv = (-(2 * (L * L : ℕ) : ℂ)) • ψv := by
    have hH : toricHamiltonian L =
        Wᴴ * (parityCheckHam (toricSX L) + parityCheckHam (toricTStar L)) * W := by
      rw [← hconj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUHU, Matrix.one_mul,
        Matrix.mul_assoc, hUHU, Matrix.mul_one]
    calc toricHamiltonian L *ᵥ ψv
        = Wᴴ *ᵥ ((parityCheckHam (toricSX L) + parityCheckHam (toricTStar L)) *ᵥ
            ((W * Wᴴ) *ᵥ (zeroState (ToricQubit L)).ofLp)) := by
          rw [hH]; simp [ψv, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = Wᴴ *ᵥ ((parityCheckHam (toricSX L) + parityCheckHam (toricTStar L)) *ᵥ
            (zeroState (ToricQubit L)).ofLp) := by
          have hUUH : W * Wᴴ = 1 := by
            simpa [W, star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
          rw [hUUH, Matrix.one_mulVec]
      _ = Wᴴ *ᵥ ((-(toricSX L).card - 1 + (-(toricTStar L).card - 1) : ℂ) •
            (zeroState (ToricQubit L)).ofLp) := by
          rw [Matrix.add_mulVec, hPC_zero, hPC_zero, ← add_smul]
          congr 2; ring
      _ = (-(2 * (L * L : ℕ) : ℂ)) • ψv := by
          rw [Matrix.mulVec_smul]; congr 1
          rw [hcardSX, hcardTStar, Nat.cast_sub hLsq]
          push_cast; ring
  -- Use `‖P ψv - ψv‖² = 2 - 2 Re ⟨ψv, P ψv⟩` for every Hermitian involution `P` (`A_u`, `B_p`)
  have hψ_norm : ∑ x : ToricQubit L → Bool, Complex.normSq (ψv x) = 1 := by
    have h := congr_arg (fun z : ℂ ↦ z.re)
      (by
        calc dotProduct (star ψv) ψv
            = dotProduct (star (zeroState (ToricQubit L)).ofLp)
                ((W * Wᴴ) *ᵥ (zeroState (ToricQubit L)).ofLp) := by
              have hstar : star ψv = star (zeroState (ToricQubit L)).ofLp ᵥ* W := by
                ext y; simp [ψv, Matrix.mulVec, Matrix.vecMul, dotProduct, conjTranspose_apply,
                  mul_comm]
              rw [hstar, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
          _ = dotProduct (star (zeroState (ToricQubit L)).ofLp)
                (zeroState (ToricQubit L)).ofLp := by
              have hUUH : W * Wᴴ = 1 := by
                simpa [W, star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
              rw [hUUH, Matrix.one_mulVec]
          _ = 1 := by
              rw [dotProduct, Finset.sum_eq_single (fun _ ↦ false)
                (fun x _ hx ↦ by simp [zeroState_apply, hx]) (by simp)]
              simp [zeroState_apply] : dotProduct (star ψv) ψv = 1)
    have hre : (dotProduct (star ψv) ψv).re =
        ∑ x : ToricQubit L → Bool, Complex.normSq (ψv x) := by
      rw [dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      change ((starRingEnd ℂ) (ψv x) * ψv x).re = _
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
    rw [← hre, h]; rfl
  have hinv_diff : ∀ P : Matrix (ToricQubit L → Bool) (ToricQubit L → Bool) ℂ,
      Pᴴ = P → P * P = 1 →
      ∑ x, Complex.normSq ((P *ᵥ ψv - ψv) x) = 2 * (1 - (dotProduct (star ψv) (P *ᵥ ψv)).re) := by
    intro P hPh hPP
    have hPnorm : ∑ x, Complex.normSq ((P *ᵥ ψv) x) = 1 := by
      have hdot : dotProduct (star (P *ᵥ ψv)) (P *ᵥ ψv) = dotProduct (star ψv) ψv := by
        have hstar : star (P *ᵥ ψv) = (star ψv) ᵥ* Pᴴ := by
          ext y; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, conjTranspose_apply, mul_comm]
        rw [hstar, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hPh, hPP, Matrix.one_mulVec]
      have hre : ∀ v : (ToricQubit L → Bool) → ℂ,
          (dotProduct (star v) v).re = ∑ x, Complex.normSq (v x) := fun v ↦ by
        rw [dotProduct, Complex.re_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        change ((starRingEnd ℂ) (v x) * v x).re = _
        rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
      rw [← hre (P *ᵥ ψv), hdot, hre ψv, hψ_norm]
    have hexpand : ∑ x, Complex.normSq ((P *ᵥ ψv - ψv) x) =
        ∑ x, Complex.normSq ((P *ᵥ ψv) x) + ∑ x, Complex.normSq (ψv x) -
          2 * (dotProduct (star ψv) (P *ᵥ ψv)).re := by
      rw [dotProduct, Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [Pi.sub_apply, Pi.star_apply, RCLike.star_def, Complex.mul_re,
        Complex.conj_re, Complex.conj_im, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      ring
    rw [hexpand, hPnorm, hψ_norm]; ring
  have hsum_zero :
      (∑ u : Fin L × Fin L, ∑ x, Complex.normSq ((pauliXPow (toricAMask u) *ᵥ ψv - ψv) x)) +
      (∑ p : Fin L × Fin L, ∑ x, Complex.normSq ((pauliZPow (toricBMask p) *ᵥ ψv - ψv) x)) = 0 := by
    have hX : ∀ u : Fin L × Fin L,
        ∑ x, Complex.normSq ((pauliXPow (toricAMask u) *ᵥ ψv - ψv) x) =
          2 * (1 - (dotProduct (star ψv) (pauliXPow (toricAMask u) *ᵥ ψv)).re) := fun u ↦
      hinv_diff _ (pauliXPow_isHermitian _).eq
        (by rw [pauliXPow_mul, boolVec_add_self, pauliXPow_zero])
    have hZ : ∀ p : Fin L × Fin L,
        ∑ x, Complex.normSq ((pauliZPow (toricBMask p) *ᵥ ψv - ψv) x) =
          2 * (1 - (dotProduct (star ψv) (pauliZPow (toricBMask p) *ᵥ ψv)).re) := fun p ↦
      hinv_diff _ (pauliZPow_isHermitian _).eq
        (by rw [pauliZPow_mul, boolVec_add_self, pauliZPow_zero])
    simp_rw [hX, hZ, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hdotH : (dotProduct (star ψv) (toricHamiltonian L *ᵥ ψv)).re = -(2 * (L * L : ℕ) : ℝ) := by
      rw [hEig, dotProduct_smul, smul_eq_mul]
      have h1 : dotProduct (star ψv) ψv = 1 := by
        have hre : (dotProduct (star ψv) ψv).re = 1 := by
          rw [← hψ_norm, dotProduct, Complex.re_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          change ((starRingEnd ℂ) (ψv x) * ψv x).re = _
          rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
        have him : (dotProduct (star ψv) ψv).im = 0 := by
          rw [dotProduct, Complex.im_sum]
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          change ((starRingEnd ℂ) (ψv x) * ψv x).im = 0
          rw [mul_comm, Complex.mul_conj, Complex.ofReal_im]
        exact Complex.ext hre him
      rw [h1, mul_one]; norm_cast
    have hsplitH : (dotProduct (star ψv) (toricHamiltonian L *ᵥ ψv)).re =
        -(∑ u : Fin L × Fin L, (dotProduct (star ψv) (pauliXPow (toricAMask u) *ᵥ ψv)).re) -
        (∑ p : Fin L × Fin L, (dotProduct (star ψv) (pauliZPow (toricBMask p) *ᵥ ψv)).re) := by
      rw [toricHamiltonian_eq, toricXHam_eq, toricZHam_eq, Matrix.add_mulVec,
        Matrix.neg_mulVec, Matrix.neg_mulVec, dotProduct_add, dotProduct_neg, dotProduct_neg,
        Matrix.sum_mulVec, Matrix.sum_mulVec, dotProduct_sum, dotProduct_sum,
        Complex.add_re, Complex.neg_re, Complex.neg_re, Complex.re_sum, Complex.re_sum]
      ring
    linarith
  have hnonnegX : ∀ u : Fin L × Fin L,
      0 ≤ ∑ x, Complex.normSq ((pauliXPow (toricAMask u) *ᵥ ψv - ψv) x) :=
    fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  have hnonnegZ : ∀ p : Fin L × Fin L,
      0 ≤ ∑ x, Complex.normSq ((pauliZPow (toricBMask p) *ᵥ ψv - ψv) x) :=
    fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  have hX0 : ∑ u : Fin L × Fin L,
      ∑ x, Complex.normSq ((pauliXPow (toricAMask u) *ᵥ ψv - ψv) x) = 0 :=
    le_antisymm (by linarith [Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) ↦ hnonnegZ p])
      (Finset.sum_nonneg fun u _ ↦ hnonnegX u)
  have hZ0 : ∑ p : Fin L × Fin L,
      ∑ x, Complex.normSq ((pauliZPow (toricBMask p) *ᵥ ψv - ψv) x) = 0 := by linarith
  rw [hAdjMat]
  refine ⟨fun u ↦ ?_, fun p ↦ ?_⟩
  · have hu0 := (Finset.sum_eq_zero_iff_of_nonneg (fun u' _ ↦ hnonnegX u')).mp hX0 u
      (Finset.mem_univ u)
    ext x
    have hx0 := (Finset.sum_eq_zero_iff_of_nonneg (fun x' _ ↦ Complex.normSq_nonneg _)).mp hu0 x
      (Finset.mem_univ x)
    exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp hx0)
  · have hp0 := (Finset.sum_eq_zero_iff_of_nonneg (fun p' _ ↦ hnonnegZ p')).mp hZ0 p
      (Finset.mem_univ p)
    ext x
    have hx0 := (Finset.sum_eq_zero_iff_of_nonneg (fun x' _ ↦ Complex.normSq_nonneg _)).mp hp0 x
      (Finset.mem_univ x)
    exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp hx0)

/-- Torus-local `L × L` grid embedding onto `toricSX L ∪ {toricAncilla1 L hL}` (`L ≥ 2`):
row `r < L - 1 - L/2` maps to `v(c, L/2 + 1 + r)`, row `L - 1 - L/2` maps to `h(c, 0)`, and
row `r > L - 1 - L/2` maps to `v(c, r - (L - L/2))`. -/
def toricXGridEmbed (L : ℕ) (hL : 2 ≤ L) : Fin L × Fin L ↪ ToricQubit L where
  toFun rc :=
    if h1 : rc.1.1 < L - 1 - L / 2 then
      (true, rc.2, ⟨L / 2 + 1 + rc.1.1, by omega⟩)
    else if rc.1.1 = L - 1 - L / 2 then
      (false, rc.2, ⟨0, by omega⟩)
    else
      (true, rc.2, ⟨rc.1.1 - (L - L / 2), by have := rc.1.2; omega⟩)
  inj' a b h := by
    have ha := a.1.2; have hb := b.1.2
    dsimp only at h
    split_ifs at h <;>
    · have h1 := congr_arg Prod.fst h
      have h2 := congr_arg (fun q : ToricQubit L ↦ q.2.1) h
      have h3 := congr_arg (fun q : ToricQubit L ↦ q.2.2.1) h
      dsimp only at h1 h2 h3
      first | exact absurd h1 (by decide) | exact Prod.ext (Fin.ext (by omega)) h2

theorem toricXGridEmbed_apply (L : ℕ) (hL : 2 ≤ L) (rc : Fin L × Fin L) :
    toricXGridEmbed L hL rc =
      if h1 : rc.1.1 < L - 1 - L / 2 then
        (true, rc.2, ⟨L / 2 + 1 + rc.1.1, by omega⟩)
      else if rc.1.1 = L - 1 - L / 2 then
        (false, rc.2, ⟨0, by omega⟩)
      else
        (true, rc.2, ⟨rc.1.1 - (L - L / 2), by have := rc.1.2; omega⟩) := by rfl

/-- Torus-local `L × L` grid embedding onto `toricTStar L ∪ {toricAncilla2 L hL}` (`L ≥ 2`):
row `r < L/2` maps to `h(c, r + 1)`, row `L/2` maps to `v(c, L/2)`, and row `r > L/2` maps to
`h(c, r)`. -/
def toricZGridEmbed (L : ℕ) (hL : 2 ≤ L) : Fin L × Fin L ↪ ToricQubit L where
  toFun rc :=
    if h1 : rc.1.1 < L / 2 then
      (false, rc.2, ⟨rc.1.1 + 1, by omega⟩)
    else if rc.1.1 = L / 2 then
      (true, rc.2, ⟨L / 2, by omega⟩)
    else
      (false, rc.2, ⟨rc.1.1, rc.1.2⟩)
  inj' a b h := by
    have ha := a.1.2; have hb := b.1.2
    dsimp only at h
    split_ifs at h <;>
    · have h1 := congr_arg Prod.fst h
      have h2 := congr_arg (fun q : ToricQubit L ↦ q.2.1) h
      have h3 := congr_arg (fun q : ToricQubit L ↦ q.2.2.1) h
      dsimp only at h1 h2 h3
      first | exact absurd h1 (by decide) | exact Prod.ext (Fin.ext (by omega)) h2

theorem toricZGridEmbed_apply (L : ℕ) (hL : 2 ≤ L) (rc : Fin L × Fin L) :
    toricZGridEmbed L hL rc =
      if h1 : rc.1.1 < L / 2 then
        (false, rc.2, ⟨rc.1.1 + 1, by omega⟩)
      else if rc.1.1 = L / 2 then
        (true, rc.2, ⟨L / 2, by omega⟩)
      else
        (false, rc.2, ⟨rc.1.1, rc.1.2⟩) := by rfl

/-- Free grid coordinate mapped by `toricXGridEmbed` to `toricAncilla1 L hL`. -/
def toricXFreeCoord (L : ℕ) (hL : 2 ≤ L) : Fin L × Fin L :=
  (⟨L - 1 - L / 2, by omega⟩, ⟨L / 2, by omega⟩)

/-- Free grid coordinate mapped by `toricZGridEmbed` to `toricAncilla2 L hL`. -/
def toricZFreeCoord (L : ℕ) (hL : 2 ≤ L) : Fin L × Fin L :=
  (⟨L / 2, by omega⟩, ⟨(L / 2 + 1) % L, Nat.mod_lt _ (by omega)⟩)

theorem toricXGridEmbed_free (L : ℕ) (hL : 2 ≤ L) :
    toricXGridEmbed L hL (toricXFreeCoord L hL) = toricAncilla1 L hL := by
  rw [toricXGridEmbed_apply, toricXFreeCoord, toricAncilla1_eq]; simp

theorem toricZGridEmbed_free (L : ℕ) (hL : 2 ≤ L) :
    toricZGridEmbed L hL (toricZFreeCoord L hL) = toricAncilla2 L hL := by
  rw [toricZGridEmbed_apply, toricZFreeCoord, toricAncilla2_eq]; simp

/-- `toricXGridEmbed L hL` and `toricZGridEmbed L hL` are disjoint and partition `ToricQubit L`,
mapping `univ.erase (toricXFreeCoord L hL)` to `toricSX L` and `univ.erase (toricZFreeCoord L hL)`
to `toricTStar L`. -/
theorem toricGridEmbed_partition (L : ℕ) (hL : 2 ≤ L) :
    (∀ a b : Fin L × Fin L, toricXGridEmbed L hL a ≠ toricZGridEmbed L hL b) ∧
    (∀ q : ToricQubit L,
      (∃ a : Fin L × Fin L, toricXGridEmbed L hL a = q) ∨
      (∃ b : Fin L × Fin L, toricZGridEmbed L hL b = q)) ∧
    ((Finset.univ.erase (toricXFreeCoord L hL)).map (toricXGridEmbed L hL) = toricSX L) ∧
    ((Finset.univ.erase (toricZFreeCoord L hL)).map (toricZGridEmbed L hL) = toricTStar L) := by
  have hXrange : ∀ q : ToricQubit L, (∃ a, toricXGridEmbed L hL a = q) ↔
      (q ∈ toricSX L ∨ q = toricAncilla1 L hL) := by
    intro ⟨b, x, y⟩; constructor
    · rintro ⟨⟨r, c⟩, h⟩
      rw [toricXGridEmbed_apply] at h; dsimp only at h
      split_ifs at h
      · left; rw [mem_toricSX]; right
        have hb := congr_arg Prod.fst h; have hy := congr_arg (fun z : ToricQubit L ↦ z.2.2.1) h
        dsimp at hb hy; exact ⟨hb.symm, by dsimp only; omega⟩
      · have hb := congr_arg Prod.fst h; have hx := congr_arg (fun z : ToricQubit L ↦ z.2.1.1) h
        have hy := congr_arg (fun z : ToricQubit L ↦ z.2.2.1) h
        dsimp at hb hx hy
        by_cases hxm : x.1 = L / 2
        · right; rw [toricAncilla1_eq]
          exact Prod.ext hb.symm (Prod.ext (Fin.ext hxm) (Fin.ext hy.symm))
        · left; rw [mem_toricSX]; left; exact ⟨hb.symm, hy.symm, hxm⟩
      · left; rw [mem_toricSX]; right
        have hb := congr_arg Prod.fst h; have hy := congr_arg (fun z : ToricQubit L ↦ z.2.2.1) h
        dsimp at hb hy; exact ⟨hb.symm, by dsimp only; omega⟩
    · intro hq
      have hspec : (b = false ∧ y.1 = 0) ∨ (b = true ∧ y.1 ≠ L / 2) := by
        rcases hq with h | h
        · rw [mem_toricSX] at h; rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2⟩ <;> tauto
        · rw [toricAncilla1_eq] at h
          have hb := congr_arg Prod.fst h; have hy := congr_arg (fun z : ToricQubit L ↦ z.2.2.1) h
          dsimp at hb hy; exact Or.inl ⟨hb, hy⟩
      rcases hspec with ⟨rfl, hy0⟩ | ⟨rfl, hym⟩
      · refine ⟨(⟨L - 1 - L / 2, by omega⟩, x), ?_⟩
        rw [toricXGridEmbed_apply]; simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte]
        exact Prod.ext rfl (Prod.ext rfl (Fin.ext hy0.symm))
      · by_cases hlt : y.1 < L / 2
        · refine ⟨(⟨L - L / 2 + y.1, by omega⟩, x), ?_⟩
          have h1 : ¬ (L - L / 2 + y.1 < L - 1 - L / 2) := by omega
          have h2 : L - L / 2 + y.1 ≠ L - 1 - L / 2 := by omega
          rw [toricXGridEmbed_apply]; simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
          exact Prod.ext rfl (Prod.ext rfl (Fin.ext (by dsimp; omega)))
        · refine ⟨(⟨y.1 - (L / 2 + 1), by omega⟩, x), ?_⟩
          have h1 : y.1 - (L / 2 + 1) < L - 1 - L / 2 := by omega
          rw [toricXGridEmbed_apply]; simp only [h1, ↓reduceDIte]
          exact Prod.ext rfl (Prod.ext rfl (Fin.ext (by dsimp; omega)))
  have hZrange : ∀ q : ToricQubit L, (∃ b, toricZGridEmbed L hL b = q) ↔
      (q ∈ toricTStar L ∨ q = toricAncilla2 L hL) := by
    intro ⟨b, x, y⟩; constructor
    · rintro ⟨⟨r, c⟩, h⟩
      rw [toricZGridEmbed_apply] at h; dsimp only at h
      split_ifs at h
      · left; rw [mem_toricTStar]; left
        have hb := congr_arg Prod.fst h; have hy := congr_arg (fun z : ToricQubit L ↦ z.2.2.1) h
        dsimp at hb hy; exact ⟨hb.symm, by dsimp only; omega⟩
      · have hb := congr_arg Prod.fst h; have hx := congr_arg (fun z : ToricQubit L ↦ z.2.1.1) h
        have hy := congr_arg (fun z : ToricQubit L ↦ z.2.2.1) h
        dsimp at hb hx hy
        by_cases hxm : x.1 = (L / 2 + 1) % L
        · right; rw [toricAncilla2_eq]
          exact Prod.ext hb.symm (Prod.ext (Fin.ext hxm) (Fin.ext hy.symm))
        · left; rw [mem_toricTStar]; right; exact ⟨hb.symm, hy.symm, hxm⟩
      · left; rw [mem_toricTStar]; left
        have hb := congr_arg Prod.fst h; have hy := congr_arg (fun z : ToricQubit L ↦ z.2.2.1) h
        dsimp at hb hy; exact ⟨hb.symm, by dsimp only; omega⟩
    · intro hq
      have hspec : (b = false ∧ y.1 ≠ 0) ∨ (b = true ∧ y.1 = L / 2) := by
        rcases hq with h | h
        · rw [mem_toricTStar] at h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2, _⟩ <;> tauto
        · rw [toricAncilla2_eq] at h
          have hb := congr_arg Prod.fst h; have hy := congr_arg (fun z : ToricQubit L ↦ z.2.2.1) h
          dsimp at hb hy; exact Or.inr ⟨hb, hy⟩
      rcases hspec with ⟨rfl, hy0⟩ | ⟨rfl, hym⟩
      · by_cases hle : y.1 ≤ L / 2
        · refine ⟨(⟨y.1 - 1, by omega⟩, x), ?_⟩
          have h1 : y.1 - 1 < L / 2 := by omega
          rw [toricZGridEmbed_apply]; simp only [h1, ↓reduceDIte]
          exact Prod.ext rfl (Prod.ext rfl (Fin.ext (by dsimp; omega)))
        · refine ⟨(⟨y.1, by omega⟩, x), ?_⟩
          have h1 : ¬ (y.1 < L / 2) := by omega
          have h2 : y.1 ≠ L / 2 := by omega
          rw [toricZGridEmbed_apply]; simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
      · refine ⟨(⟨L / 2, by omega⟩, x), ?_⟩
        rw [toricZGridEmbed_apply]; simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte]
        exact Prod.ext rfl (Prod.ext rfl (Fin.ext hym.symm))
  have hpart := toricEdge_partition hL
  refine ⟨fun a b heq ↦ ?_, fun q ↦ ?_, ?_, ?_⟩
  · have h1 := (hXrange _).mp ⟨a, rfl⟩
    have h2 := (hZrange _).mp ⟨b, heq.symm⟩
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact Finset.disjoint_left.mp hpart.1 h1 h2
    · exact hpart.2.2.2.1 (h2 ▸ h1)
    · exact hpart.2.2.1 (h1 ▸ h2)
    · exact hpart.2.2.2.2.2.1 (h1.symm.trans h2)
  · rcases hpart.2.2.2.2.2.2 q with h | h | h | h
    · exact Or.inl ((hXrange q).mpr (Or.inl h))
    · exact Or.inr ((hZrange q).mpr (Or.inl h))
    · exact Or.inl ((hXrange q).mpr (Or.inr h))
    · exact Or.inr ((hZrange q).mpr (Or.inr h))
  · ext q; simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨a, hne, rfl⟩
      rcases (hXrange _).mp ⟨a, rfl⟩ with h | h
      · exact h
      · exact absurd ((toricXGridEmbed L hL).injective (h.trans (toricXGridEmbed_free L hL).symm))
          hne
    · intro hq
      obtain ⟨a, ha⟩ := (hXrange q).mpr (Or.inl hq)
      refine ⟨a, fun h ↦ hpart.2.1 ?_, ha⟩
      rw [← toricXGridEmbed_free L hL, ← h, ha]; exact hq
  · ext q; simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨b, hne, rfl⟩
      rcases (hZrange _).mp ⟨b, rfl⟩ with h | h
      · exact h
      · exact absurd ((toricZGridEmbed L hL).injective (h.trans (toricZGridEmbed_free L hL).symm))
          hne
    · intro hq
      obtain ⟨b, hb⟩ := (hZrange q).mpr (Or.inl hq)
      refine ⟨b, fun h ↦ hpart.2.2.2.2.1 ?_, hb⟩
      rw [← toricZGridEmbed_free L hL, ← h, hb]; exact hq

/-- Every Manhattan-distance-`≤ 1` grid edge maps under `toricXGridEmbed` to `toricDist ≤ 2`. -/
theorem toricXGridEmbed_local (L : ℕ) (hL : 2 ≤ L) {a b : Fin L × Fin L}
    (hab : gridManhattanDist a b ≤ 1) :
    toricDist (toricXGridEmbed L hL a) (toricXGridEmbed L hL b) ≤ 2 := by
  rcases a with ⟨ar, ac⟩; rcases b with ⟨br, bc⟩
  have hstep_adj : ∀ x y : Fin L, Int.natAbs ((x.1 : ℤ) - (y.1 : ℤ)) ≤ 1 →
      x = y ∨ y = finAdd1 x ∨ x = finAdd1 y := fun x y h ↦ by
    have hx := x.2; have hy := y.2
    by_cases hxy : x.1 = y.1
    · exact Or.inl (Fin.ext hxy)
    · by_cases hlt : x.1 < y.1
      · right; left; ext; rw [finAdd1_val, Nat.mod_eq_of_lt (by omega : x.1 + 1 < L)]; omega
      · right; right; ext; rw [finAdd1_val, Nat.mod_eq_of_lt (by omega : y.1 + 1 < L)]; omega
  have h0sub : (⟨L - 1, by omega⟩ : Fin L) = finSub1 ⟨0, by omega⟩ := by
    ext; rw [finSub1_val]; simp only [zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L)]
  rw [gridManhattanDist_eq] at hab; dsimp only at hab
  have ha1 := ar.2; have hb1 := br.2
  by_cases hr : ar = br
  · subst hr
    have hc := hstep_adj ac bc (by omega)
    have h2 := cycDist_two_mul_step hL ac bc hc
    simp only [toricDist_eq, toricXGridEmbed_apply]
    split_ifs <;> simp only [toricCoord_true, toricCoord_false, cycDist_self, add_zero]
    · exact h2.1
    · exact h2.2
    · exact h2.1
  · have hc : ac = bc := Fin.ext (by have : ar.1 ≠ br.1 := fun h ↦ hr (Fin.ext h); omega)
    subst hc
    suffices hsym : ∀ r₁ r₂ : Fin L, r₂.1 = r₁.1 + 1 →
        toricDist (toricXGridEmbed L hL (r₁, ac)) (toricXGridEmbed L hL (r₂, ac)) ≤ 2 by
      by_cases hlt : ar.1 < br.1
      · exact hsym ar br (by omega)
      · rw [toricDist_symm]
        exact hsym br ar (by have : ar.1 ≠ br.1 := fun h ↦ hr (Fin.ext h); omega)
    intro r₁ r₂ hr12
    simp only [toricDist_eq, toricXGridEmbed_apply]
    have ho1 := cycDist_two_mul_off1 hL ac ac (Or.inl rfl)
    split_ifs with h1 h2 h3 h4 h5 h6
    · simp only [toricCoord_true, cycDist_self, zero_add]
      exact (cycDist_two_mul_step hL ⟨L / 2 + 1 + r₁.1, by omega⟩ ⟨L / 2 + 1 + r₂.1, by omega⟩
        (Or.inr (Or.inl (Fin.ext (by
          rw [finAdd1_val, Nat.mod_eq_of_lt (by dsimp only; omega)]; dsimp only; omega))))).2
    · simp only [toricCoord_true, toricCoord_false]
      have hy : (⟨L / 2 + 1 + r₁.1, by omega⟩ : Fin L) = finSub1 ⟨0, by omega⟩ := by
        rw [← h0sub]; exact Fin.ext (by dsimp only; omega)
      have ho2 := cycDist_two_mul_off1 hL ⟨0, by omega⟩ ⟨L / 2 + 1 + r₁.1, by omega⟩ (Or.inr hy)
      dsimp only at ho2
      rw [cycDist_symm (⟨2 * (L / 2 + 1 + r₁.1) + 1, _⟩ : Fin (2 * L))]; omega
    · omega
    · omega
    · omega
    · simp only [toricCoord_false, toricCoord_true]
      have hr20 : r₂.1 - (L - L / 2) = 0 := by omega
      have ho2 := cycDist_two_mul_off1 hL ⟨0, by omega⟩ ⟨0, by omega⟩ (Or.inl rfl)
      dsimp only at ho2
      rw [cycDist_symm (⟨2 * ac.1 + 1, _⟩ : Fin (2 * L))]
      have hfin : (⟨2 * (r₂.1 - (L - L / 2)) + 1, by omega⟩ : Fin (2 * L)) =
          ⟨2 * 0 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hfin]; omega
    · omega
    · omega
    · simp only [toricCoord_true, cycDist_self, zero_add]
      exact (cycDist_two_mul_step hL ⟨r₁.1 - (L - L / 2), by omega⟩ ⟨r₂.1 - (L - L / 2), by omega⟩
        (Or.inr (Or.inl (Fin.ext (by
          rw [finAdd1_val, Nat.mod_eq_of_lt (by dsimp only; omega)]; dsimp only; omega))))).2

/-- Every Manhattan-distance-`≤ 1` grid edge maps under `toricZGridEmbed` to `toricDist ≤ 2`. -/
theorem toricZGridEmbed_local (L : ℕ) (hL : 2 ≤ L) {a b : Fin L × Fin L}
    (hab : gridManhattanDist a b ≤ 1) :
    toricDist (toricZGridEmbed L hL a) (toricZGridEmbed L hL b) ≤ 2 := by
  rcases a with ⟨ar, ac⟩; rcases b with ⟨br, bc⟩
  have hstep_adj : ∀ x y : Fin L, Int.natAbs ((x.1 : ℤ) - (y.1 : ℤ)) ≤ 1 →
      x = y ∨ y = finAdd1 x ∨ x = finAdd1 y := fun x y h ↦ by
    have hx := x.2; have hy := y.2
    by_cases hxy : x.1 = y.1
    · exact Or.inl (Fin.ext hxy)
    · by_cases hlt : x.1 < y.1
      · right; left; ext; rw [finAdd1_val, Nat.mod_eq_of_lt (by omega : x.1 + 1 < L)]; omega
      · right; right; ext; rw [finAdd1_val, Nat.mod_eq_of_lt (by omega : y.1 + 1 < L)]; omega
  rw [gridManhattanDist_eq] at hab; dsimp only at hab
  have ha1 := ar.2; have hb1 := br.2
  by_cases hr : ar = br
  · subst hr
    have hc := hstep_adj ac bc (by omega)
    have h2 := cycDist_two_mul_step hL ac bc hc
    simp only [toricDist_eq, toricZGridEmbed_apply]
    split_ifs <;> simp only [toricCoord_true, toricCoord_false, cycDist_self, add_zero]
    · exact h2.2
    · exact h2.1
    · exact h2.2
  · have hc : ac = bc := Fin.ext (by have : ar.1 ≠ br.1 := fun h ↦ hr (Fin.ext h); omega)
    subst hc
    suffices hsym : ∀ r₁ r₂ : Fin L, r₂.1 = r₁.1 + 1 →
        toricDist (toricZGridEmbed L hL (r₁, ac)) (toricZGridEmbed L hL (r₂, ac)) ≤ 2 by
      by_cases hlt : ar.1 < br.1
      · exact hsym ar br (by omega)
      · rw [toricDist_symm]
        exact hsym br ar (by have : ar.1 ≠ br.1 := fun h ↦ hr (Fin.ext h); omega)
    intro r₁ r₂ hr12
    simp only [toricDist_eq, toricZGridEmbed_apply]
    have ho1 := cycDist_two_mul_off1 hL ac ac (Or.inl rfl)
    split_ifs with h1 h2 h3 h4 h5 h6
    · simp only [toricCoord_false, cycDist_self, zero_add]
      exact (cycDist_two_mul_step hL ⟨r₁.1 + 1, by omega⟩ ⟨r₂.1 + 1, by omega⟩
        (Or.inr (Or.inl (Fin.ext (by
          rw [finAdd1_val, Nat.mod_eq_of_lt (by dsimp only; omega)]; dsimp only; omega))))).1
    · simp only [toricCoord_false, toricCoord_true]
      have hr1m : r₁.1 + 1 = L / 2 := by omega
      have ho2 := cycDist_two_mul_off1 hL ⟨L / 2, by omega⟩ ⟨L / 2, by omega⟩ (Or.inl rfl)
      dsimp only at ho2
      rw [cycDist_symm (⟨2 * ac.1 + 1, _⟩ : Fin (2 * L))]
      have hfin : (⟨2 * (r₁.1 + 1), by omega⟩ : Fin (2 * L)) =
          ⟨2 * (L / 2), by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hfin]; omega
    · omega
    · omega
    · omega
    · simp only [toricCoord_true, toricCoord_false]
      have hsub : (⟨L / 2, by omega⟩ : Fin L) = finSub1 r₂ := by
        ext; rw [finSub1_val]
        have : r₂.1 + L - 1 = (L / 2) + L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have ho2 := cycDist_two_mul_off1 hL r₂ ⟨L / 2, by omega⟩ (Or.inr hsub)
      dsimp only at ho2
      rw [cycDist_symm (⟨2 * (L / 2) + 1, _⟩ : Fin (2 * L))]; omega
    · omega
    · omega
    · simp only [toricCoord_false, cycDist_self, zero_add]
      exact (cycDist_two_mul_step hL r₁ r₂
        (Or.inr (Or.inl (Fin.ext (by
          rw [finAdd1_val, Nat.mod_eq_of_lt (by omega)]; omega))))).1

end ToricGroundStateAndGridEmbeddings

section TwoIsingLoopEquivalenceAndTheorem2

/-- Linearized `Fin (L * L) ↪ ToricQubit L` embedding of `toricSX L ∪ {toricAncilla1 L hL}`
sending the last index `L * L - 1` to `toricAncilla1 L hL`. -/
noncomputable def toricXLoopEmbed (L : ℕ) (hL : 2 ≤ L) : Fin (L * L) ↪ ToricQubit L :=
  let e0 : Fin (L * L) ≃ Fin L × Fin L := finProdFinEquiv.symm
  let σ : Equiv.Perm (Fin (L * L)) :=
    Equiv.swap ⟨L * L - 1, by have : 1 ≤ L * L := (by nlinarith); omega⟩
      (e0.symm (toricXFreeCoord L hL))
  (σ.trans e0).toEmbedding.trans (toricXGridEmbed L hL)

/-- Linearized `Fin (L * L) ↪ ToricQubit L` embedding of `toricTStar L ∪ {toricAncilla2 L hL}`
sending the last index `L * L - 1` to `toricAncilla2 L hL`. -/
noncomputable def toricZLoopEmbed (L : ℕ) (hL : 2 ≤ L) : Fin (L * L) ↪ ToricQubit L :=
  let e0 : Fin (L * L) ≃ Fin L × Fin L := finProdFinEquiv.symm
  let σ : Equiv.Perm (Fin (L * L)) :=
    Equiv.swap ⟨L * L - 1, by have : 1 ≤ L * L := (by nlinarith); omega⟩
      (e0.symm (toricZFreeCoord L hL))
  (σ.trans e0).toEmbedding.trans (toricZGridEmbed L hL)

/-- Circuit mapping `toricHamiltonian L` (`L ≥ 2`) to two uncoupled `L²`-qubit classical Ising
loops `isingLoop (L * L)` (`main.tex:66-68, 285-291`). -/
noncomputable def toricToTwoIsingLoopsCircuit (L : ℕ) (hL : 2 ≤ L) :
    LayeredCircuit (ToricQubit L) :=
  toricWCircuit L ++
    zipLayers
      (LayeredCircuit.embed (toricXLoopEmbed L hL) (blellochSuffixXor (L * L)))
      (LayeredCircuit.embed (toricZLoopEmbed L hL) (blellochSuffixXor (L * L)))

/-- **Two-Ising-Loop Equivalence of the 2D Toric Code (`main.tex:66-68, 285-291`)**: for every
`L ≥ 2`, `toricToTwoIsingLoopsCircuit L hL` is a valid disjoint-qubit circuit of depth
`≤ 54 * L + 1 + 2 * Nat.clog 2 (L * L)` that conjugates `toricHamiltonian L` to the sum of two
disjoint `L²`-qubit classical Ising loops `isingLoop (L * L)` on `toricXLoopEmbed L hL` and
`toricZLoopEmbed L hL`. -/
theorem toric_equiv_two_isingLoops (L : ℕ) (hL : 2 ≤ L) :
    IsValidLayeredCircuit (toricToTwoIsingLoopsCircuit L hL) ∧
    (toricToTwoIsingLoopsCircuit L hL).depth ≤ 54 * L + 1 + 2 * Nat.clog 2 (L * L) ∧
    (∀ i j : Fin (L * L), toricXLoopEmbed L hL i ≠ toricZLoopEmbed L hL j) ∧
    (toricToTwoIsingLoopsCircuit L hL).matrix * toricHamiltonian L *
        (toricToTwoIsingLoopsCircuit L hL).matrixᴴ =
      embedMatrix (toricXLoopEmbed L hL) (isingLoop (L * L)) +
      embedMatrix (toricZLoopEmbed L hL) (isingLoop (L * L)) := by
  obtain ⟨hvW, hdW, _, hconjW⟩ := toricWCircuit_conj_hamiltonian hL
  obtain ⟨hdisjXZ, hcoverXZ, hmapX, hmapZ⟩ := toricGridEmbed_partition L hL
  have hLsq1 : 1 ≤ L * L := by nlinarith
  have hdisjLoop : ∀ i j : Fin (L * L), toricXLoopEmbed L hL i ≠ toricZLoopEmbed L hL j :=
    fun i j ↦ hdisjXZ _ _
  have hcoverLoop : ∀ q : ToricQubit L,
      (∃ i : Fin (L * L), toricXLoopEmbed L hL i = q) ∨
      (∃ j : Fin (L * L), toricZLoopEmbed L hL j = q) := fun q ↦ by
    let e0 : Fin (L * L) ≃ Fin L × Fin L := finProdFinEquiv.symm
    rcases hcoverXZ q with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · left
      let σ : Equiv.Perm (Fin (L * L)) :=
        Equiv.swap ⟨L * L - 1, by omega⟩ (e0.symm (toricXFreeCoord L hL))
      exact ⟨σ.symm (e0.symm a), by simp [toricXLoopEmbed, e0, σ]⟩
    · right
      let σ : Equiv.Perm (Fin (L * L)) :=
        Equiv.swap ⟨L * L - 1, by omega⟩ (e0.symm (toricZFreeCoord L hL))
      exact ⟨σ.symm (e0.symm b), by simp [toricZLoopEmbed, e0, σ]⟩
  let EX := LayeredCircuit.embed (toricXLoopEmbed L hL) (blellochSuffixXor (L * L))
  let EZ := LayeredCircuit.embed (toricZLoopEmbed L hL) (blellochSuffixXor (L * L))
  have hsupp := disjoint_support_embed (toricXLoopEmbed L hL) (toricZLoopEmbed L hL) hdisjLoop
    (blellochSuffixXor (L * L)) (blellochSuffixXor (L * L))
  have hvB := isValidLayeredCircuit_blellochSuffixXor (L * L)
  have hdB := depth_blellochSuffixXor_le (L * L)
  refine ⟨hvW.append (isValidLayeredCircuit_zipLayers (hvB.embed _) (hvB.embed _) hsupp), ?_,
    hdisjLoop, ?_⟩
  · rw [toricToTwoIsingLoopsCircuit, LayeredCircuit.depth_append, depth_zipLayers,
      LayeredCircuit.depth_embed, LayeredCircuit.depth_embed, max_self]; omega
  · have hLsq2 : 2 ≤ L * L := by nlinarith
    have hXlast : toricXLoopEmbed L hL ⟨L * L - 1, by omega⟩ = toricAncilla1 L hL := by
      simp [toricXLoopEmbed, toricXGridEmbed_free]
    have hZlast : toricZLoopEmbed L hL ⟨L * L - 1, by omega⟩ = toricAncilla2 L hL := by
      simp [toricZLoopEmbed, toricZGridEmbed_free]
    have hfinSet : (Finset.univ.filter fun i : Fin (L * L) ↦ i.1 + 1 < L * L) =
        Finset.univ.erase ⟨L * L - 1, by omega⟩ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true,
        ne_eq, Fin.ext_iff]; omega
    have hmapLoopX : (Finset.univ.erase (⟨L * L - 1, by omega⟩ : Fin (L * L))).map
        (toricXLoopEmbed L hL) = toricSX L := by
      rw [← hmapX]; ext q; simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨i, hi, rfl⟩
        refine ⟨_, fun h ↦ hi ?_, rfl⟩
        have h' : toricXLoopEmbed L hL i = toricXGridEmbed L hL (toricXFreeCoord L hL) := by
          simpa [toricXLoopEmbed] using congr_arg (toricXGridEmbed L hL) h
        exact (toricXLoopEmbed L hL).injective
          (h'.trans (toricXGridEmbed_free L hL |>.trans hXlast.symm))
      · rintro ⟨a, ha, rfl⟩
        let e0 : Fin (L * L) ≃ Fin L × Fin L := finProdFinEquiv.symm
        let σ : Equiv.Perm (Fin (L * L)) :=
          Equiv.swap ⟨L * L - 1, by omega⟩ (e0.symm (toricXFreeCoord L hL))
        refine ⟨σ.symm (e0.symm a), fun h ↦ ha ?_, by simp [toricXLoopEmbed, e0, σ]⟩
        have h' := congr_arg (toricXLoopEmbed L hL) h
        simp only [toricXLoopEmbed, e0, σ, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
          Equiv.trans_apply, Equiv.apply_symm_apply] at h'
        have h'' : toricXGridEmbed L hL a = toricXGridEmbed L hL (toricXFreeCoord L hL) :=
          h'.trans (hXlast.trans (toricXGridEmbed_free L hL).symm)
        exact (toricXGridEmbed L hL).injective h''
    have hmapLoopZ : (Finset.univ.erase (⟨L * L - 1, by omega⟩ : Fin (L * L))).map
        (toricZLoopEmbed L hL) = toricTStar L := by
      rw [← hmapZ]; ext q; simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨i, hi, rfl⟩
        refine ⟨_, fun h ↦ hi ?_, rfl⟩
        have h' : toricZLoopEmbed L hL i = toricZGridEmbed L hL (toricZFreeCoord L hL) := by
          simpa [toricZLoopEmbed] using congr_arg (toricZGridEmbed L hL) h
        exact (toricZLoopEmbed L hL).injective
          (h'.trans (toricZGridEmbed_free L hL |>.trans hZlast.symm))
      · rintro ⟨b, hb, rfl⟩
        let e0 : Fin (L * L) ≃ Fin L × Fin L := finProdFinEquiv.symm
        let σ : Equiv.Perm (Fin (L * L)) :=
          Equiv.swap ⟨L * L - 1, by omega⟩ (e0.symm (toricZFreeCoord L hL))
        refine ⟨σ.symm (e0.symm b), fun h ↦ hb ?_, by simp [toricZLoopEmbed, e0, σ]⟩
        have h' := congr_arg (toricZLoopEmbed L hL) h
        simp only [toricZLoopEmbed, e0, σ, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
          Equiv.trans_apply, Equiv.apply_symm_apply] at h'
        have h'' : toricZGridEmbed L hL b = toricZGridEmbed L hL (toricZFreeCoord L hL) :=
          h'.trans (hZlast.trans (toricZGridEmbed_free L hL).symm)
        exact (toricZGridEmbed L hL).injective h''
    have hEmbedPC : ∀ (φ : Fin (L * L) ↪ ToricQubit L) (S : Finset (ToricQubit L)),
        (Finset.univ.erase (⟨L * L - 1, by omega⟩ : Fin (L * L))).map φ = S →
        embedMatrix φ (parityCheckHamFin (L * L)) = parityCheckHam S := by
      intro φ S hmap
      rw [parityCheckHamFin_eq, hfinSet, parityCheckHam_eq, parityCheckHam_eq, embedMatrix_sub,
        embedMatrix_neg, embedMatrix_sum, embedMatrix_pauliZPow]
      congr 1
      · congr 1
        rw [← hmap, Finset.sum_map]
        exact Finset.sum_congr rfl fun i _ ↦ embedMatrix_pauliZAt φ i
      · congr 1; funext q
        rw [maskOfFinset_apply]
        by_cases hex : ∃ i : Fin (L * L), φ i = q
        · obtain ⟨i, rfl⟩ := hex
          rw [liftMask_apply_range, maskOfFinset_apply, ← hmap]
          apply decide_eq_decide.mpr
          rw [Finset.mem_map]
          exact ⟨fun h ↦ ⟨i, h, rfl⟩, fun ⟨j, hj, hji⟩ ↦ φ.injective hji ▸ hj⟩
        · push Not at hex
          rw [liftMask_apply_not_range φ _ hex]
          symm; rw [decide_eq_false_iff_not, ← hmap, Finset.mem_map]
          rintro ⟨i, _, hi⟩; exact hex i hi
    let BX := (blellochSuffixXor (L * L)).matrix
    let φX := toricXLoopEmbed L hL
    let φZ := toricZLoopEmbed L hL
    have hBX_U := (blellochSuffixXor (L * L)).matrix_mem_unitaryGroup
    have hBX_mul : BX * BXᴴ = 1 := by
      simpa [BX, star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hBX_U
    have hEX : EX.matrix = embedMatrix φX BX :=
      LayeredCircuit.embed_matrix_eq_embedMatrix φX (blellochSuffixXor (L * L))
    have hEZ : EZ.matrix = embedMatrix φZ BX :=
      LayeredCircuit.embed_matrix_eq_embedMatrix φZ (blellochSuffixXor (L * L))
    have hZip : (zipLayers EX EZ).matrix = embedMatrix φZ BX * embedMatrix φX BX := by
      rw [matrix_zipLayers_of_disjoint hsupp, hEX, hEZ]
    have hOne : ∀ φ : Fin (L * L) ↪ ToricQubit L, embedMatrix φ (1 : Matrix _ _ ℂ) = 1 :=
      fun φ ↦ by
        simpa using
          (LayeredCircuit.embed_matrix_eq_embedMatrix φ ([] : LayeredCircuit (Fin (L * L)))).symm
    have hConjLoop := blellochSuffixXor_conj_parityCheckHamFin (L * L) hLsq2
    have hMat : (toricToTwoIsingLoopsCircuit L hL).matrix =
        (embedMatrix φZ BX * embedMatrix φX BX) * (toricWCircuit L).matrix := by
      rw [toricToTwoIsingLoopsCircuit, LayeredCircuit.matrix_append, hZip]
    have hTermX : (embedMatrix φZ BX * embedMatrix φX BX) *
        embedMatrix φX (parityCheckHamFin (L * L)) *
        (embedMatrix φZ BX * embedMatrix φX BX)ᴴ = embedMatrix φX (isingLoop (L * L)) := by
      rw [conjTranspose_mul, embedMatrix_conjTranspose, embedMatrix_conjTranspose]
      have h1 : embedMatrix φX BX * embedMatrix φX (parityCheckHamFin (L * L)) *
          embedMatrix φX BXᴴ = embedMatrix φX (isingLoop (L * L)) := by
        rw [← embedMatrix_mul, ← embedMatrix_mul, hConjLoop]
      have hcomm := commute_embedMatrix_of_partition φX φZ hdisjLoop hcoverLoop
        (isingLoop (L * L)) BX
      calc embedMatrix φZ BX * embedMatrix φX BX *
            embedMatrix φX (parityCheckHamFin (L * L)) *
            (embedMatrix φX BXᴴ * embedMatrix φZ BXᴴ)
          = embedMatrix φZ BX *
              (embedMatrix φX BX * embedMatrix φX (parityCheckHamFin (L * L)) *
                embedMatrix φX BXᴴ) * embedMatrix φZ BXᴴ := by simp [Matrix.mul_assoc]
        _ = embedMatrix φZ BX * embedMatrix φX (isingLoop (L * L)) * embedMatrix φZ BXᴴ := by
            rw [h1]
        _ = embedMatrix φX (isingLoop (L * L)) * (embedMatrix φZ BX * embedMatrix φZ BXᴴ) := by
            rw [← hcomm.eq, Matrix.mul_assoc]
        _ = embedMatrix φX (isingLoop (L * L)) := by
            rw [← embedMatrix_mul, hBX_mul, hOne φZ, Matrix.mul_one]
    have hTermZ : (embedMatrix φZ BX * embedMatrix φX BX) *
        embedMatrix φZ (parityCheckHamFin (L * L)) *
        (embedMatrix φZ BX * embedMatrix φX BX)ᴴ = embedMatrix φZ (isingLoop (L * L)) := by
      rw [conjTranspose_mul, embedMatrix_conjTranspose, embedMatrix_conjTranspose]
      have hcomm := commute_embedMatrix_of_partition φX φZ hdisjLoop hcoverLoop
        BX (parityCheckHamFin (L * L))
      calc embedMatrix φZ BX * embedMatrix φX BX *
            embedMatrix φZ (parityCheckHamFin (L * L)) *
            (embedMatrix φX BXᴴ * embedMatrix φZ BXᴴ)
          = embedMatrix φZ BX *
              (embedMatrix φX BX * embedMatrix φZ (parityCheckHamFin (L * L)) *
                embedMatrix φX BXᴴ) * embedMatrix φZ BXᴴ := by simp [Matrix.mul_assoc]
        _ = embedMatrix φZ BX *
              (embedMatrix φZ (parityCheckHamFin (L * L)) *
                (embedMatrix φX BX * embedMatrix φX BXᴴ)) * embedMatrix φZ BXᴴ := by
            rw [hcomm.eq]; simp [Matrix.mul_assoc]
        _ = embedMatrix φZ BX * embedMatrix φZ (parityCheckHamFin (L * L)) *
              embedMatrix φZ BXᴴ := by
            rw [← embedMatrix_mul, hBX_mul, hOne φX, Matrix.mul_one]
        _ = embedMatrix φZ (isingLoop (L * L)) := by
            rw [← embedMatrix_mul, ← embedMatrix_mul, hConjLoop]
    rw [hMat, conjTranspose_mul]
    calc embedMatrix φZ BX * embedMatrix φX BX * (toricWCircuit L).matrix * toricHamiltonian L *
          ((toricWCircuit L).matrixᴴ * (embedMatrix φZ BX * embedMatrix φX BX)ᴴ)
        = (embedMatrix φZ BX * embedMatrix φX BX) *
            ((toricWCircuit L).matrix * toricHamiltonian L * (toricWCircuit L).matrixᴴ) *
            (embedMatrix φZ BX * embedMatrix φX BX)ᴴ := by simp [Matrix.mul_assoc]
      _ = (embedMatrix φZ BX * embedMatrix φX BX) *
            (embedMatrix φX (parityCheckHamFin (L * L)) +
              embedMatrix φZ (parityCheckHamFin (L * L))) *
            (embedMatrix φZ BX * embedMatrix φX BX)ᴴ := by
          rw [hconjW, hEmbedPC φX (toricSX L) hmapLoopX, hEmbedPC φZ (toricTStar L) hmapLoopZ]
      _ = embedMatrix φX (isingLoop (L * L)) + embedMatrix φZ (isingLoop (L * L)) := by
          rw [Matrix.mul_add, Matrix.add_mul, hTermX, hTermZ]

/-- Pre-processing circuit for **Theorem 2** (`main.tex:69-71`) on the `L × L` 2D Toric Code
(`L ≥ 2`, `β : ℝ`): runs two disjoint `toricDist ≤ 2` copies of `gridParitySplitCircuit L β` +
free-ancilla Hadamard in parallel across `toricXGridEmbed L hL` and `toricZGridEmbed L hL`
(total depth `≤ 4 * L - 3`). -/
noncomputable def toricGibbsPreCircuit (L : ℕ) (hL : 2 ≤ L) (β : ℝ) :
    LayeredCircuit (ToricQubit L) :=
  zipLayers
    (LayeredCircuit.embed (toricXGridEmbed L hL)
      (gridParitySplitCircuit L β ++ [[hadamardGate (toricXFreeCoord L hL)]]))
    (LayeredCircuit.embed (toricZGridEmbed L hL)
      (gridParitySplitCircuit L β ++ [[hadamardGate (toricZFreeCoord L hL)]]))

/-- **Theorem 2 (2D Toric Code Local Hybrid Gibbs Sampling, all `L ≥ 2`, `β : ℝ`,
`main.tex:69-71`)**: the hybrid quantum Gibbs sampling protocol with torus-local pre-processing
`toricGibbsPreCircuit L hL β` (valid, `toricDist ≤ 2`, depth `≤ 4 * L - 3`), one simultaneous
computational-basis measurement of all `2 L²` qubits, and torus-local post-processing
`(toricWCircuit L).adjoint` (valid, `toricDist ≤ 2`, depth `≤ 54 * L + 1`) prepares the exact
thermal Gibbs state `gibbsDensity (toricHamiltonian L) β`. -/
theorem toric_code_local_gibbs_sampling (L : ℕ) (hL : 2 ≤ L) (β : ℝ) :
    IsValidLayeredCircuit (toricGibbsPreCircuit L hL β) ∧
    IsValidLayeredCircuit (toricWCircuit L).adjoint ∧
    (toricGibbsPreCircuit L hL β).depth ≤ 4 * L - 3 ∧
    (toricWCircuit L).adjoint.depth ≤ 54 * L + 1 ∧
    IsLocalLayeredCircuit toricDist 2 (toricGibbsPreCircuit L hL β) ∧
    IsLocalLayeredCircuit toricDist 2 (toricWCircuit L).adjoint ∧
    gibbsSampleState (toricGibbsPreCircuit L hL β) (toricWCircuit L).adjoint =
      gibbsDensity (toricHamiltonian L) β := by
  obtain ⟨hvW, hdW, hlW, hconjW⟩ := toricWCircuit_conj_hamiltonian hL
  obtain ⟨hdisjXZ, hcoverXZ, hmapX, hmapZ⟩ := toricGridEmbed_partition L hL
  let C₁ : LayeredCircuit (Fin L × Fin L) :=
    gridParitySplitCircuit L β ++ [[hadamardGate (toricXFreeCoord L hL)]]
  let C₂ : LayeredCircuit (Fin L × Fin L) :=
    gridParitySplitCircuit L β ++ [[hadamardGate (toricZFreeCoord L hL)]]
  have hvH : ∀ q : Fin L × Fin L, IsValidLayeredCircuit [[hadamardGate q]] := fun q ↦ by
    rw [isValidLayeredCircuit_iff]; intro L' hL'
    rw [List.mem_singleton] at hL'; subst hL'; simp [isDisjointLayer_iff]
  have hlH : ∀ q : Fin L × Fin L,
      IsLocalLayeredCircuit gridManhattanDist 1 [[hadamardGate q]] := fun q ↦ by
    rw [isLocalLayeredCircuit_iff]; intro L' hL' g hg _ _ _ _ hEq
    rw [List.mem_singleton] at hL'; subst hL'
    rw [List.mem_singleton] at hg; subst hg
    rw [hadamardGate_eq] at hEq; cases hEq
  have hvC1 : IsValidLayeredCircuit C₁ :=
    (isValidLayeredCircuit_gridParitySplitCircuit L β).append (hvH _)
  have hvC2 : IsValidLayeredCircuit C₂ :=
    (isValidLayeredCircuit_gridParitySplitCircuit L β).append (hvH _)
  have hlC1 : IsLocalLayeredCircuit gridManhattanDist 1 C₁ :=
    (isLocalLayeredCircuit_gridParitySplitCircuit L β).append (hlH _)
  have hlC2 : IsLocalLayeredCircuit gridManhattanDist 1 C₂ :=
    (isLocalLayeredCircuit_gridParitySplitCircuit L β).append (hlH _)
  have hscale : ∀ C : LayeredCircuit (Fin L × Fin L),
      IsLocalLayeredCircuit gridManhattanDist 1 C →
      IsLocalLayeredCircuit (fun a b ↦ 2 * gridManhattanDist a b) 2 C := by
    intro C hC
    rw [isLocalLayeredCircuit_iff] at hC ⊢
    intro L' hL' g hg q₁ q₂ hne U hEq
    have := hC L' hL' g hg q₁ q₂ hne U hEq; omega
  have hsupp := disjoint_support_embed (toricXGridEmbed L hL) (toricZGridEmbed L hL) hdisjXZ C₁ C₂
  refine ⟨isValidLayeredCircuit_zipLayers (hvC1.embed _) (hvC2.embed _) hsupp,
    hvW.adjoint, ?_, by rw [LayeredCircuit.depth_adjoint]; exact hdW,
    isLocalLayeredCircuit_zipLayers
      ((hscale C₁ hlC1).embed _ fun _ _ h ↦ toricXGridEmbed_local L hL (by omega))
      ((hscale C₂ hlC2).embed _ fun _ _ h ↦ toricZGridEmbed_local L hL (by omega)),
    hlW.adjoint, ?_⟩
  · rw [toricGibbsPreCircuit, depth_zipLayers, LayeredCircuit.depth_embed,
      LayeredCircuit.depth_embed]
    have hdG := depth_gridParitySplitCircuit_le L β
    simp only [LayeredCircuit.depth_append, LayeredCircuit.depth_cons, LayeredCircuit.depth_nil]
    omega
  · let E : (ToricQubit L → Bool) → ℝ :=
      fun x ↦ parityCheckEnergy (toricSX L) x + parityCheckEnergy (toricTStar L) x
    refine gibbsSampleState_eq_gibbsDensity (toricGibbsPreCircuit L hL β)
      (toricWCircuit L).adjoint E (toricHamiltonian L) β ?_ ?_
    · intro x
      have hamp1 := parityState_hadamard_amp_sq (gridParitySplitCircuit L β)
        (toricXFreeCoord L hL) β (gridParitySplitCircuit_apply_zeroState (by omega) β)
        (x ∘ toricXGridEmbed L hL)
      have hamp2 := parityState_hadamard_amp_sq (gridParitySplitCircuit L β)
        (toricZFreeCoord L hL) β (gridParitySplitCircuit_apply_zeroState (by omega) β)
        (x ∘ toricZGridEmbed L hL)
      have hprod := zipLayers_embed_apply_zeroState (toricXGridEmbed L hL)
        (toricZGridEmbed L hL) hdisjXZ hcoverXZ C₁ C₂ x
      change ‖(unitaryEquiv
        (zipLayers (LayeredCircuit.embed (toricXGridEmbed L hL) C₁)
          (LayeredCircuit.embed (toricZGridEmbed L hL) C₂)).unitary
        (zeroState (ToricQubit L))).ofLp x‖ ^ 2 = _
      rw [hprod, norm_mul, mul_pow, hamp1, hamp2, div_mul_div_comm, ← Real.exp_add, ← mul_add]
      have hE1 : ∀ y : ToricQubit L → Bool,
          parityCheckEnergy (Finset.univ.erase (toricXFreeCoord L hL))
            (y ∘ toricXGridEmbed L hL) = parityCheckEnergy (toricSX L) y := fun y ↦ by
        rw [← hmapX, parityCheckEnergy_image_eq]
      have hE2 : ∀ y : ToricQubit L → Bool,
          parityCheckEnergy (Finset.univ.erase (toricZFreeCoord L hL))
            (y ∘ toricZGridEmbed L hL) = parityCheckEnergy (toricTStar L) y := fun y ↦ by
        rw [← hmapZ, parityCheckEnergy_image_eq]
      rw [hE1 x, hE2 x,
        ← sum_exp_add_of_partition (toricXGridEmbed L hL) (toricZGridEmbed L hL) hdisjXZ hcoverXZ
          (parityCheckEnergy (Finset.univ.erase (toricXFreeCoord L hL)))
          (parityCheckEnergy (Finset.univ.erase (toricZFreeCoord L hL))) β]
      congr 1; refine Finset.sum_congr rfl fun y _ ↦ by rw [hE1 y, hE2 y]
    · have hdiag : Matrix.diagonal (fun x : ToricQubit L → Bool ↦ (E x : ℂ)) =
          parityCheckHam (toricSX L) + parityCheckHam (toricTStar L) := by
        rw [parityCheckHam_eq_diagonal, parityCheckHam_eq_diagonal, Matrix.diagonal_add]
        congr 1; funext x; simp [E]
      have hU := (toricWCircuit L).matrix_mem_unitaryGroup
      have hUHU : (toricWCircuit L).matrixᴴ * (toricWCircuit L).matrix = 1 := by
        simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
      rw [hdiag, ← hconjW, LayeredCircuit.matrix_adjoint, conjTranspose_conjTranspose,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUHU, Matrix.one_mul, Matrix.mul_assoc, hUHU,
        Matrix.mul_one]

end TwoIsingLoopEquivalenceAndTheorem2

end Papers.arxiv_2511_10839
