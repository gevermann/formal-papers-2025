module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy Skaras, Paul Ginsparg, "Process
   Tomography for Clifford Unitaries", arXiv:2505.08069, https://arxiv.org/abs/2505.08069, DOI:
   https://doi.org/10.1103/zjfb-3jzb. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_08069.SynthesisCNOT
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# O(n² / log n) Clifford Circuit Synthesis from Symplectic Matrices

Completes Bruhat decomposition of `Sp(2n, 𝔽₂)` together with Four-Russians synthesis of phase/CZ
(`Sym(n, 𝔽₂)`) layers over `{H, S, CNOT}` (Aaronson–Gottesman 2004; Patel–Markov–Hayes 2008).
Every symplectic matrix `S ∈ Sp(2n, 𝔽₂)` is compiled to a circuit `synthClifford S : Circuit n`
over `cliffordGateSet` realizing `S` with at most `O(n² / log n)` gates unconditionally under
standard Lean axioms.

## Main definitions

* `Papers.arxiv_2505_08069.synthesisBlockWidth`: Four-Russians block width
  `max 1 (⌊log₂ n⌋ / 2)`.
* `Papers.arxiv_2505_08069.synthClifford`: compiles any `S ∈ Sp(2n, 𝔽₂)` to an `{H, S, CNOT}`
  circuit with symplectic representation `S` and `O(n² / log n)` gates.

## Main results

* `synthClifford_isOver`: `synthClifford S` uses only gates from `cliffordGateSet = {H, S, CNOT}`.
* `cliffordSymplectic_synthClifford`: `synthClifford S` has symplectic matrix `S`.
* `cliffordSymplectic_surjective`: `cliffordSymplectic n : cliffordGroup n →* Sp(2n, 𝔽₂)` is
  surjective.
* `synthClifford_length_bound`: explicit `O(n² / log n)` gate count bound for all `n ≥ 2`.
-/

public section

namespace Papers.arxiv_2505_08069

open Matrix Finset Cslib.Quantum
open scoped BigOperators

/-! ### Bruhat linear-algebra lemma -/

private theorem isUnit_det_of_mulVec_injective {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2))
    (hinj : ∀ v : Fin n → ZMod 2, A *ᵥ v = 0 → v = 0) : IsUnit A.det := by
  have hfun_inj : Function.Injective (fun v : Fin n → ZMod 2 ↦ A *ᵥ v) := by
    intro v w hvw
    dsimp only at hvw
    have h0 : A *ᵥ (v + w) = 0 := by
      rw [Matrix.mulVec_add, hvw]
      ext i; exact zmod2_add_self _
    have hvw0 := hinj (v + w) h0
    ext i
    have hi := congrFun hvw0 i
    have := congrArg (· + w i) hi
    simpa [Pi.add_apply, add_assoc, zmod2_add_self] using this
  have hsurj : Function.Surjective (fun v : Fin n → ZMod 2 ↦ A *ᵥ v) :=
    Finite.injective_iff_surjective.mp hfun_inj
  choose col hcol using fun j : Fin n ↦ hsurj (Pi.single j 1)
  let B : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.of fun i j ↦ col j i
  have hAB : A * B = 1 := by
    ext i j
    have hmul : (A * B) i j = (A *ᵥ col j) i := by
      rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      rfl
    have hcj : A *ᵥ col j = Pi.single j 1 := hcol j
    rw [hmul, hcj, Matrix.one_apply]
    by_cases h : i = j <;> simp [h]
  exact isUnit_iff_exists_inv.mpr ⟨B.det, by rw [← Matrix.det_mul, hAB, Matrix.det_one]⟩

private theorem symplectic_block_relations {n : ℕ} (S : Matrix.symplecticGroup (Fin n) (ZMod 2)) :
    let A := S.1.toBlocks₁₁
    let C := S.1.toBlocks₁₂
    let B := S.1.toBlocks₂₁
    let D := S.1.toBlocks₂₂
    Dᵀ * C = Cᵀ * D ∧ Dᵀ * A + Cᵀ * B = 1 ∧ D * Bᵀ = B * Dᵀ := by
  intro A C B D
  have hS : S.1 = Matrix.fromBlocks A C B D := (Matrix.fromBlocks_toBlocks S.1).symm
  have hmem1 : S.1 * Matrix.J (Fin n) (ZMod 2) * S.1ᵀ = Matrix.J (Fin n) (ZMod 2) := S.2
  have hmem2 : S.1ᵀ * Matrix.J (Fin n) (ZMod 2) * S.1 = Matrix.J (Fin n) (ZMod 2) :=
    SymplecticGroup.mem_iff'.mp S.2
  rw [hS, J_zmod2_eq_fromBlocks, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at hmem1 hmem2
  have h1 := congrArg Matrix.toBlocks₂₂ hmem1
  have h2 := congrArg Matrix.toBlocks₂₂ hmem2
  have h3 := congrArg Matrix.toBlocks₂₁ hmem2
  simp only [Matrix.toBlocks_fromBlocks₂₂, Matrix.toBlocks_fromBlocks₂₁, Matrix.mul_zero,
    Matrix.mul_one, add_zero, zero_add] at h1 h2 h3
  exact ⟨mat_eq_of_add_eq_zero h2, h3, mat_eq_of_add_eq_zero h1⟩

/-- For any symplectic matrix `S ∈ Sp(2n, 𝔽₂)`, there exists a subset `T : Finset (Fin n)` of
qubits such that `(sympHLayer T * S.1).toBlocks₂₂` is invertible over `ZMod 2`. -/
private theorem exists_hadamardSubset_invertible_block {n : ℕ}
    (S : Matrix.symplecticGroup (Fin n) (ZMod 2)) :
    ∃ T : Finset (Fin n), IsUnit (sympHLayer T * S.1).toBlocks₂₂.det := by
  classical
  set A := S.1.toBlocks₁₁
  set C := S.1.toBlocks₁₂
  set B := S.1.toBlocks₂₁
  set D := S.1.toBlocks₂₂
  have hS : S.1 = Matrix.fromBlocks A C B D := (Matrix.fromBlocks_toBlocks S.1).symm
  obtain ⟨hDC, _, _⟩ := symplectic_block_relations S
  let indepSet : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun I ↦ LinearIndependent (ZMod 2) (fun i : I ↦ D i.1)
  have hne : indepSet.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact linearIndependent_empty_type
  obtain ⟨I₀, hI₀_mem, hI₀_max⟩ := Finset.exists_max_image indepSet Finset.card hne
  have hI₀_li : LinearIndependent (ZMod 2) (fun i : I₀ ↦ D i.1) :=
    (Finset.mem_filter.mp hI₀_mem).2
  refine ⟨I₀ᶜ, ?_⟩
  set D₁ : Matrix (Fin n) (Fin n) (ZMod 2) := (sympHLayer I₀ᶜ * S.1).toBlocks₂₂
  have hD₁_row (i : Fin n) : D₁ i = if i ∈ I₀ then D i else C i := by
    have hmul : sympHLayer I₀ᶜ * S.1 =
        Matrix.fromBlocks
          ((1 + Matrix.diagonal (fun k ↦ if k ∈ I₀ᶜ then (1 : ZMod 2) else 0)) * A +
            Matrix.diagonal (fun k ↦ if k ∈ I₀ᶜ then (1 : ZMod 2) else 0) * B)
          ((1 + Matrix.diagonal (fun k ↦ if k ∈ I₀ᶜ then (1 : ZMod 2) else 0)) * C +
            Matrix.diagonal (fun k ↦ if k ∈ I₀ᶜ then (1 : ZMod 2) else 0) * D)
          (Matrix.diagonal (fun k ↦ if k ∈ I₀ᶜ then (1 : ZMod 2) else 0) * A +
            (1 + Matrix.diagonal (fun k ↦ if k ∈ I₀ᶜ then (1 : ZMod 2) else 0)) * B)
          (Matrix.diagonal (fun k ↦ if k ∈ I₀ᶜ then (1 : ZMod 2) else 0) * C +
            (1 + Matrix.diagonal (fun k ↦ if k ∈ I₀ᶜ then (1 : ZMod 2) else 0)) * D) := by
      rw [sympHLayer_eq, hS, Matrix.fromBlocks_multiply]
    have hD₁_eq : D₁ = Matrix.diagonal (fun k ↦ if k ∈ I₀ᶜ then (1 : ZMod 2) else 0) * C +
        (1 + Matrix.diagonal (fun k ↦ if k ∈ I₀ᶜ then (1 : ZMod 2) else 0)) * D := by
      simp only [D₁, hmul, Matrix.toBlocks_fromBlocks₂₂]
    ext j
    rw [hD₁_eq, Matrix.add_apply, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply,
      Matrix.diagonal_mul, Matrix.diagonal_mul]
    by_cases hi : i ∈ I₀
    · simp [hi, Finset.mem_compl]
    · simp [hi, Finset.mem_compl, zmod2_add_self]
  apply isUnit_det_of_mulVec_injective
  intro v hv
  have hDv_I₀ : ∀ i ∈ I₀, (D *ᵥ v) i = 0 := by
    intro i hi
    have h1 := congrFun hv i
    simp only [Matrix.mulVec, dotProduct, hD₁_row i, ite_eq_left hi, Pi.zero_apply] at h1
    exact h1
  have hD_span (j : Fin n) : D j ∈ Submodule.span (ZMod 2) (Set.range (fun i : I₀ ↦ D i.1)) := by
    by_cases hj : j ∈ I₀
    · exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
    · by_contra hnot
      let J : Finset (Fin n) := insert j I₀
      have hjJ : j ∈ J := Finset.mem_insert_self j I₀
      have hins_li : LinearIndependent (ZMod 2) (fun i : J ↦ D i.1) := by
        rw [linearIndependent_iff']
        intro s g hg k hk
        have hzero : (∑ x ∈ s, g x • D x.1) = 0 := hg
        by_cases hjm : (⟨j, hjJ⟩ : J) ∈ s
        · have hgj : g ⟨j, hjJ⟩ = 0 := by
            by_contra hne0
            have h1 := zmod2_eq_one_of_ne_zero hne0
            have hsplit := Finset.add_sum_erase s (fun x : J ↦ g x • D x.1) hjm
            rw [hzero, h1, one_smul] at hsplit
            have hDj_eq : D j = ∑ x ∈ s.erase ⟨j, hjJ⟩, g x • D x.1 := by
              ext col
              have hcol := congrFun hsplit col
              simp only [Pi.add_apply, Pi.zero_apply] at hcol
              have := congrArg (· + (∑ x ∈ s.erase ⟨j, hjJ⟩, g x • D x.1) col) hcol
              simpa [add_assoc, zmod2_add_self] using this
            apply hnot
            rw [hDj_eq]
            refine Submodule.sum_mem _ fun x hx ↦ ?_
            have hxne : x.1 ≠ j := fun hxj ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext hxj)
            have hxI₀ : x.1 ∈ I₀ := (Finset.mem_insert.mp x.2).resolve_left hxne
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨x.1, hxI₀⟩, rfl⟩)
          by_cases hkj : k.1 = j
          · have hkeq : k = ⟨j, hjJ⟩ := Subtype.ext hkj
            rw [hkeq]; exact hgj
          · let s' : Finset I₀ := (s.erase ⟨j, hjJ⟩).attach.image
              fun x ↦ ⟨x.1.1, (Finset.mem_insert.mp x.1.2).resolve_left
                (fun h ↦ (Finset.mem_erase.mp x.2).1 (Subtype.ext h))⟩
            let g' : I₀ → ZMod 2 := fun y ↦ g ⟨y.1, Finset.mem_insert_of_mem y.2⟩
            have hsum' : ∑ y ∈ s', g' y • D y.1 = 0 := by
              rw [Finset.sum_image]
              · have h1 := Finset.add_sum_erase s (fun x : J ↦ g x • D x.1) hjm
                rw [hgj, zero_smul, zero_add, hzero] at h1
                exact (Finset.sum_attach (s.erase ⟨j, hjJ⟩) (fun x : J ↦ g x • D x.1)).trans h1
              · intro a _ b _ hab
                dsimp only at hab
                exact Subtype.ext (Subtype.ext (congrArg (Subtype.val : I₀ → Fin n) hab))
            have hkI₀ : k.1 ∈ I₀ := (Finset.mem_insert.mp k.2).resolve_left hkj
            have hks' : ⟨k.1, hkI₀⟩ ∈ s' :=
              Finset.mem_image.mpr ⟨⟨k, Finset.mem_erase.mpr
                ⟨fun heq ↦ hkj (congrArg Subtype.val heq), hk⟩⟩, Finset.mem_attach _ _, rfl⟩
            exact linearIndependent_iff'.mp hI₀_li s' g' hsum' ⟨k.1, hkI₀⟩ hks'
        · let s' : Finset I₀ := s.attach.image fun x : { y : J // y ∈ s } ↦ ⟨x.1.1,
            (Finset.mem_insert.mp x.1.2).resolve_left
              (fun h ↦ hjm ((Subtype.ext h : x.1 = ⟨j, hjJ⟩) ▸ x.2))⟩
          let g' : I₀ → ZMod 2 := fun y ↦ g ⟨y.1, Finset.mem_insert_of_mem y.2⟩
          have hsum' : ∑ y ∈ s', g' y • D y.1 = 0 := by
            rw [Finset.sum_image]
            · exact (Finset.sum_attach s (fun x : J ↦ g x • D x.1)).trans hzero
            · intro a _ b _ hab
              dsimp only at hab
              exact Subtype.ext (Subtype.ext (congrArg (Subtype.val : I₀ → Fin n) hab))
          have hkj : k.1 ≠ j := fun h ↦ hjm ((Subtype.ext h : k = ⟨j, hjJ⟩) ▸ hk)
          have hkI₀ : k.1 ∈ I₀ := (Finset.mem_insert.mp k.2).resolve_left hkj
          have hks' : ⟨k.1, hkI₀⟩ ∈ s' :=
            Finset.mem_image.mpr ⟨⟨k, hk⟩, Finset.mem_attach _ _, rfl⟩
          exact linearIndependent_iff'.mp hI₀_li s' g' hsum' ⟨k.1, hkI₀⟩ hks'
      have hins_mem : J ∈ indepSet :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hins_li⟩
      have hcard_le := hI₀_max J hins_mem
      rw [Finset.card_insert_of_notMem hj] at hcard_le
      omega
  have hDv : D *ᵥ v = 0 := by
    ext j
    refine Submodule.span_induction (p := fun x _ ↦ x ⬝ᵥ v = 0) ?_ ?_ ?_ ?_ (hD_span j)
    · rintro _ ⟨i, rfl⟩; exact hDv_I₀ i.1 i.2
    · simp
    · intro x y _ _ hx hy; rw [add_dotProduct, hx, hy, add_zero]
    · intro a x _ hx; rw [smul_dotProduct, hx, smul_zero]
  set w : Fin n → ZMod 2 := C *ᵥ v
  have hw_supp : ∀ i, i ∉ I₀ → w i = 0 := by
    intro i hi
    have h1 := congrFun hv i
    simp only [Matrix.mulVec, dotProduct, hD₁_row i, ite_eq_right hi, Pi.zero_apply] at h1
    exact h1
  have hDtw : Dᵀ *ᵥ w = 0 := by
    calc Dᵀ *ᵥ (C *ᵥ v) = (Dᵀ * C) *ᵥ v := Matrix.mulVec_mulVec _ _ _
      _ = (Cᵀ * D) *ᵥ v := by rw [hDC]
      _ = Cᵀ *ᵥ (D *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hDv, Matrix.mulVec_zero]
  have hlin_comb : ∑ i : I₀, w i.1 • D i.1 = 0 := by
    ext k
    have hk := congrFun hDtw k
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hk
    rw [Finset.sum_apply, Pi.zero_apply, ← hk]
    have hsplit : ∑ i : Fin n, D i k * w i = ∑ i ∈ I₀, D i k * w i := by
      symm
      refine Finset.sum_subset (Finset.subset_univ I₀) fun i _ hi ↦ ?_
      rw [hw_supp i hi, mul_zero]
    rw [hsplit, ← Finset.sum_attach I₀ (fun i ↦ D i k * w i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_comm]
  have hw_I₀ : ∀ i ∈ I₀, w i = 0 := fun i hi ↦
    linearIndependent_iff'.mp hI₀_li Finset.univ (fun x : I₀ ↦ w x.1) hlin_comb
      ⟨i, hi⟩ (Finset.mem_univ _)
  have hCv : C *ᵥ v = 0 := by
    ext i
    by_cases hi : i ∈ I₀
    · exact hw_I₀ i hi
    · exact hw_supp i hi
  have hSv : S.1 *ᵥ Sum.elim 0 v = 0 := by
    ext x
    rw [hS, Matrix.fromBlocks_mulVec]
    cases x with
    | inl i => simp [hCv]
    | inr i => simp [hDv]
  have hinv := congrArg (S⁻¹.1 *ᵥ ·) hSv
  rw [Matrix.mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one,
    Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
  ext i
  exact congrFun hinv (Sum.inr i)

/-! ### Four-Russians Phase/CZ synthesis (`Sym(n, 𝔽₂)` in `O(n² / log n)` gates) -/

private def phaseSymp {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2) :=
  Matrix.fromBlocks 1 M 0 1

private theorem phaseSymp_zero (n : ℕ) : phaseSymp (0 : Matrix (Fin n) (Fin n) (ZMod 2)) = 1 := by
  simp [phaseSymp, Matrix.fromBlocks_one]

private theorem phaseSymp_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) (ZMod 2)) :
    phaseSymp A * phaseSymp B = phaseSymp (A + B) := by
  simp [phaseSymp, Matrix.fromBlocks_multiply, add_comm]

private theorem phaseSymp_conj_cnot {n : ℕ} (l : List (RowOp n))
    (hinv : cnotMat l * cnotMat l = 1) (P : Matrix (Fin n) (Fin n) (ZMod 2)) :
    sympOfCircuit (cnotCircuit l) * phaseSymp P * sympOfCircuit (cnotCircuit l) =
      phaseSymp ((cnotMat l)ᵀ * P * cnotMat l) := by
  rw [sympOfCircuit_cnotCircuit]
  have hEinv : (cnotMat l)⁻¹ = cnotMat l := Matrix.inv_eq_right_inv hinv
  have hEt : (cnotMat l)ᵀ * (cnotMat l)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hinv, Matrix.transpose_one]
  rw [hEinv, phaseSymp, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, add_zero, zero_add, hEt, hinv]
  rfl

/-- Synthesize a sum of CZ pairs `S : Finset (Fin n × Fin n)` (each `(j, k)` with `j ≠ k`) using
`3 * S.card` gates. -/
private theorem exists_czList_circuit {n : ℕ} (S : Finset (Fin n × Fin n))
    (hS : ∀ p ∈ S, p.1 ≠ p.2) :
    ∃ C : Circuit n,
      C.IsOver cliffordGateSet ∧
      C.length = 3 * S.card ∧
      sympOfCircuit C =
        phaseSymp (∑ p ∈ S, (Matrix.single p.1 p.2 1 + Matrix.single p.2 p.1 1)) := by
  classical
  induction S using Finset.induction with
  | empty =>
    refine ⟨[], fun _ h ↦ absurd h List.not_mem_nil, by simp, ?_⟩
    simp [sympOfCircuit_nil, phaseSymp_zero]
  | @insert p S hp ih =>
    obtain ⟨C, hC, hlen, hsymp⟩ := ih (fun q hq ↦ hS q (Finset.mem_insert_of_mem hq))
    have hpne : p.1 ≠ p.2 := hS p (Finset.mem_insert_self p S)
    refine ⟨czCircuit p.1 p.2 hpne ++ C, ?_, ?_, ?_⟩
    · intro g hg
      rcases List.mem_append.mp hg with h | h
      · exact czCircuit_isOver p.1 p.2 hpne g h
      · exact hC g h
    · rw [List.length_append, czCircuit_length, hlen, Finset.card_insert_of_notMem hp]
      ring
    · rw [sympOfCircuit_append (czCircuit_isOver p.1 p.2 hpne) hC, hsymp,
        show sympOfCircuit (czCircuit p.1 p.2 hpne) =
          phaseSymp (Matrix.single p.1 p.2 1 + Matrix.single p.2 p.1 1) from by
            rw [sympOfCircuit_eq (czCircuit_isOver p.1 p.2 hpne),
              cliffordSymplectic_czCircuit, sympCZMat_eq, phaseSymp],
        phaseSymp_mul, Finset.sum_insert hp, add_comm]

/-- Synthesize a diagonal phase matrix `Matrix.diagonal d` using at most `n` `S` gates. -/
private theorem exists_diag_phaseCircuit {n : ℕ} (d : Fin n → ZMod 2) :
    ∃ C : Circuit n,
      C.IsOver cliffordGateSet ∧
      C.length ≤ n ∧
      sympOfCircuit C = phaseSymp (Matrix.diagonal d) := by
  classical
  suffices hgen : ∀ S : Finset (Fin n),
      ∃ C : Circuit n,
        C.IsOver cliffordGateSet ∧
        C.length ≤ S.card ∧
        sympOfCircuit C =
          phaseSymp (∑ j ∈ S, if d j = 1 then Matrix.single j j 1 else 0) by
    obtain ⟨C, hC, hlen, hsymp⟩ := hgen Finset.univ
    refine ⟨C, hC, hlen.trans (by simp), ?_⟩
    rw [hsymp]
    congr 1
    ext a b
    rw [Matrix.sum_apply, Finset.sum_eq_single a]
    · by_cases hab : a = b
      · subst hab
        simp only [Matrix.diagonal_apply_eq]
        rcases zmod2_eq_zero_or_one (d a) with hda | hda <;> simp [hda]
      · simp only [Matrix.diagonal_apply_ne _ hab]
        split_ifs <;> simp [hab]
    · intro x _ hx
      split_ifs <;> simp [hx]
    · simp
  intro S
  induction S using Finset.induction with
  | empty =>
    refine ⟨[], fun _ h ↦ absurd h List.not_mem_nil, by simp, ?_⟩
    simp [sympOfCircuit_nil, phaseSymp_zero]
  | @insert j S hj ih =>
    obtain ⟨C, hC, hlen, hsymp⟩ := ih
    by_cases hdj : d j = 1
    · refine ⟨placeS j :: C, ?_, ?_, ?_⟩
      · intro g hg
        rcases List.mem_cons.mp hg with rfl | h
        · exact placeS_mem_cliffordGateSet j
        · exact hC g h
      · simp [Finset.card_insert_of_notMem hj]; omega
      · rw [sympOfCircuit_cons (placeS_mem_cliffordGateSet j) hC, hsymp,
          cliffordSymplectic_placeS, sympSMat_eq]
        change phaseSymp _ * phaseSymp (Matrix.single j j 1) = _
        rw [phaseSymp_mul, Finset.sum_insert hj, ite_eq_left hdj, add_comm]
    · refine ⟨C, hC, hlen.trans (by simp [Finset.card_insert_of_notMem hj]), ?_⟩
      rw [hsymp, Finset.sum_insert hj, ite_eq_right hdj, zero_add]

/-- Inter-block Four-Russians CZ synthesis between `[s, e)` and `[e, n)` in at most
`2 * n + 3 * (e - s) * 2 ^ (e - s)` gates. -/
private theorem exists_interBlock_phaseCircuit {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (hMsym : Mᵀ = M) (s e : ℕ) (hse : s ≤ e) (hen : e ≤ n) :
    ∃ C : Circuit n,
      C.IsOver cliffordGateSet ∧
      C.length ≤ 2 * n + 3 * (e - s) * 2 ^ (e - s) ∧
      sympOfCircuit C =
        phaseSymp (Matrix.of fun a b ↦
          if (s ≤ a.1 ∧ a.1 < e ∧ e ≤ b.1) ∨ (e ≤ a.1 ∧ s ≤ b.1 ∧ b.1 < e) then M a b else 0) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · refine ⟨[], fun _ h ↦ absurd h List.not_mem_nil, by simp, ?_⟩
    rw [sympOfCircuit_nil, ← phaseSymp_zero]
    congr 1; ext a; exact Fin.elim0 a
  let pat (j : Fin n) : Fin (e - s) → ZMod 2 := fun k ↦ M ⟨s + k.1, by omega⟩ j
  let fiber (p : Fin (e - s) → ZMod 2) : Finset (Fin n) :=
    Finset.univ.filter fun j : Fin n ↦ e ≤ j.1 ∧ pat j = p
  let P_ne : Finset (Fin (e - s) → ZMod 2) :=
    (Finset.univ.erase 0).filter fun p ↦ (fiber p).Nonempty
  let rep (p : Fin (e - s) → ZMod 2) : Fin n :=
    if hp : (fiber p).Nonempty then (fiber p).min' hp else ⟨0, hn_pos⟩
  have hrep_mem : ∀ p ∈ P_ne, rep p ∈ fiber p := by
    intro p hp
    have hne : (fiber p).Nonempty := (Finset.mem_filter.mp hp).2
    simp only [rep, hne, ↓reduceDIte]
    exact Finset.min'_mem _ hne
  have hrep_ge : ∀ p ∈ P_ne, e ≤ (rep p).1 := fun p hp ↦ (Finset.mem_filter.mp (hrep_mem p hp)).2.1
  have hrep_pat : ∀ p ∈ P_ne, pat (rep p) = p := fun p hp ↦
    (Finset.mem_filter.mp (hrep_mem p hp)).2.2
  have hrep_inj : ∀ p ∈ P_ne, ∀ q ∈ P_ne, rep p = rep q → p = q := fun p hp q hq h ↦ by
    rw [← hrep_pat p hp, ← hrep_pat q hq, h]
  let opFinset : Finset (RowOp n) :=
    P_ne.biUnion fun p ↦ ((fiber p).erase (rep p)).attach.image fun j ↦
      ⟨(j.1, rep p), (Finset.mem_erase.mp j.2).1⟩
  let l : List (RowOp n) := opFinset.toList
  have hl_nodup : l.Nodup := Finset.nodup_toList opFinset
  have hl_toFinset : l.toFinset = opFinset := by ext x; simp [l]
  have hl_len : l.length ≤ n := by
    rw [Finset.length_toList]
    have hcard_le : opFinset.card ≤ (Finset.univ : Finset (Fin n)).card := by
      have hinj : Set.InjOn (fun op : RowOp n ↦ op.1.1) (opFinset : Set (RowOp n)) := by
        intro op₁ h₁ op₂ h₂ heq
        simp only [Finset.mem_coe, opFinset, Finset.mem_biUnion, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists] at h₁ h₂
        rcases h₁ with ⟨p₁, hp₁, j₁, hj₁, rfl⟩
        rcases h₂ with ⟨p₂, hp₂, j₂, hj₂, rfl⟩
        dsimp only at heq
        subst heq
        have hp : p₁ = p₂ :=
          ((Finset.mem_filter.mp (Finset.mem_of_mem_erase hj₁)).2.2).symm.trans
            (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj₂)).2.2
        subst hp
        rfl
      calc opFinset.card = (opFinset.image fun op ↦ op.1.1).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
    simpa using hcard_le
  have hl_disj : ∀ op₁ ∈ l, ∀ op₂ ∈ l, op₁.1.1 ≠ op₂.1.2 := by
    intro op₁ h₁ op₂ h₂
    rw [Finset.mem_toList] at h₁ h₂
    simp only [opFinset, Finset.mem_biUnion, Finset.mem_image, Finset.mem_attach,
      true_and, Subtype.exists] at h₁ h₂
    rcases h₁ with ⟨p₁, hp₁, j₁, hj₁, rfl⟩
    rcases h₂ with ⟨p₂, hp₂, j₂, hj₂, rfl⟩
    intro heq
    dsimp only at heq
    have hp12 : p₁ = p₂ := by
      have hpat1 : pat j₁ = p₁ := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj₁)).2.2
      rw [← hpat1, heq, hrep_pat p₂ hp₂]
    subst hp12
    exact (Finset.mem_erase.mp hj₁).1 heq
  obtain ⟨hE_eq, hE_inv⟩ := cnotMat_of_disjoint_ctrl_tgt l hl_nodup hl_disj
  let czPairs : Finset (Fin n × Fin n) :=
    P_ne.biUnion fun p ↦ (Finset.univ.filter fun k : Fin (e - s) ↦ p k = 1).image fun k ↦
      (⟨s + k.1, by omega⟩, rep p)
  have hcz_ne : ∀ q ∈ czPairs, q.1 ≠ q.2 := by
    intro q hq
    simp only [czPairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at hq
    rcases hq with ⟨p, hp, k, _, rfl⟩
    intro heq
    dsimp only at heq
    have hge := hrep_ge p hp
    have hval := congrArg Fin.val heq
    dsimp only at hval
    omega
  have hcz_card : czPairs.card ≤ (e - s) * 2 ^ (e - s) := by
    calc czPairs.card
        ≤ ∑ p ∈ P_ne, ((Finset.univ.filter fun k : Fin (e - s) ↦ p k = 1).image fun k ↦
            ((⟨s + k.1, by omega⟩ : Fin n), rep p)).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ P_ne, (e - s) := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          calc _ ≤ (Finset.univ.filter fun k : Fin (e - s) ↦ p k = 1).card := Finset.card_image_le
            _ ≤ (Finset.univ : Finset (Fin (e - s))).card :=
                Finset.card_le_card (Finset.subset_univ _)
            _ = e - s := by simp
      _ = P_ne.card * (e - s) := by simp
      _ ≤ 2 ^ (e - s) * (e - s) := by
          refine Nat.mul_le_mul_right _ ?_
          calc P_ne.card ≤ (Finset.univ : Finset (Fin (e - s) → ZMod 2)).card :=
                Finset.card_le_card (Finset.subset_univ _)
            _ = 2 ^ (e - s) := by simp [ZMod.card]
      _ = (e - s) * 2 ^ (e - s) := Nat.mul_comm _ _
  obtain ⟨C_cz, hC_cz, hlen_cz, hsymp_cz⟩ := exists_czList_circuit czPairs hcz_ne
  set E := cnotMat l
  set P : Matrix (Fin n) (Fin n) (ZMod 2) :=
    ∑ q ∈ czPairs, (Matrix.single q.1 q.2 1 + Matrix.single q.2 q.1 1)
  have h12 : Circuit.IsOver cliffordGateSet (cnotCircuit l ++ C_cz) := fun g hg ↦ by
    rcases List.mem_append.mp hg with h | h
    · exact cnotCircuit_isOver l g h
    · exact hC_cz g h
  have hcircuit_over : Circuit.IsOver cliffordGateSet (cnotCircuit l ++ C_cz ++ cnotCircuit l) := by
    intro g hg
    rcases List.mem_append.mp hg with h | h
    · exact h12 g h
    · exact cnotCircuit_isOver l g h
  refine ⟨cnotCircuit l ++ C_cz ++ cnotCircuit l, hcircuit_over, ?_, ?_⟩
  · rw [List.length_append, List.length_append, cnotCircuit_length, hlen_cz]
    have h3 : 3 * (e - s) * 2 ^ (e - s) = 3 * ((e - s) * 2 ^ (e - s)) := by ring
    omega
  · rw [sympOfCircuit_append h12 (cnotCircuit_isOver l),
      sympOfCircuit_append (cnotCircuit_isOver l) hC_cz, hsymp_cz, ← Matrix.mul_assoc,
      phaseSymp_conj_cnot l hE_inv P]
    congr 1
    have hE_lt (u a : Fin n) (ha : a.1 < e) : E u a = if u = a then 1 else 0 := by
      rw [hE_eq, hl_toFinset, Matrix.add_apply, Matrix.one_apply, Matrix.sum_apply]
      have h0 : ∑ op ∈ opFinset, Matrix.single op.1.2 op.1.1 (1 : ZMod 2) u a = 0 := by
        refine Finset.sum_eq_zero fun op hop ↦ ?_
        simp only [opFinset, Finset.mem_biUnion, Finset.mem_image, Finset.mem_attach,
          true_and, Subtype.exists] at hop
        rcases hop with ⟨p, _, j, hj, rfl⟩
        have hje : e ≤ j.1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2.1
        have hne : j ≠ a := fun h ↦ by omega
        simp [hne]
      rw [h0, add_zero]
    have hE_ge_lt (u a : Fin n) (hu : u.1 < e) (ha : e ≤ a.1) : E u a = 0 := by
      rw [hE_eq, hl_toFinset, Matrix.add_apply, Matrix.one_apply, Matrix.sum_apply]
      have hne : u ≠ a := fun h ↦ by omega
      have h0 : ∑ op ∈ opFinset, Matrix.single op.1.2 op.1.1 (1 : ZMod 2) u a = 0 := by
        refine Finset.sum_eq_zero fun op hop ↦ ?_
        simp only [opFinset, Finset.mem_biUnion, Finset.mem_image, Finset.mem_attach,
          true_and, Subtype.exists] at hop
        rcases hop with ⟨p, hp, j, _, rfl⟩
        have hre : e ≤ (rep p).1 := hrep_ge p hp
        have hne2 : rep p ≠ u := fun h ↦ by omega
        simp [hne2]
      rw [ite_eq_right hne, h0, add_zero]
    have hE_rep (p : Fin (e - s) → ZMod 2) (hp : p ∈ P_ne) (a : Fin n) :
        E (rep p) a = if a ∈ fiber p then 1 else 0 := by
      rw [hE_eq, hl_toFinset, Matrix.add_apply, Matrix.one_apply, Matrix.sum_apply]
      by_cases har : rep p = a
      · subst har
        have hmem : rep p ∈ fiber p := hrep_mem p hp
        rw [ite_eq_left rfl, ite_eq_left hmem]
        have h0 : ∑ op ∈ opFinset,
            Matrix.single op.1.2 op.1.1 (1 : ZMod 2) (rep p) (rep p) = 0 := by
          refine Finset.sum_eq_zero fun op hop ↦ ?_
          have hne : op.1.2 ≠ op.1.1 := op.2.symm
          by_cases h1 : op.1.2 = rep p
          · have h2 : op.1.1 ≠ rep p := fun h ↦ hne (h1.trans h.symm)
            simp [h2]
          · simp [h1]
        rw [h0, add_zero]
      · rw [ite_eq_right har, zero_add]
        by_cases ha : a ∈ fiber p
        · have ha_er : a ∈ (fiber p).erase (rep p) := Finset.mem_erase.mpr ⟨Ne.symm har, ha⟩
          let op₀ : RowOp n := ⟨(a, rep p), Ne.symm har⟩
          have hop₀ : op₀ ∈ opFinset := by
            simp only [opFinset, Finset.mem_biUnion, Finset.mem_image, Finset.mem_attach,
              true_and, Subtype.exists]
            exact ⟨p, hp, a, ha_er, rfl⟩
          rw [Finset.sum_eq_single op₀, ite_eq_left ha]
          · simp [op₀]
          · intro op _ hopne
            by_cases h1 : op.1.2 = rep p ∧ op.1.1 = a
            · exfalso; exact hopne (Subtype.ext (Prod.ext h1.2 h1.1))
            · simp [h1]
          · intro hnot; exact absurd hop₀ hnot
        · rw [ite_eq_right ha]
          refine Finset.sum_eq_zero fun op hop ↦ ?_
          simp only [opFinset, Finset.mem_biUnion, Finset.mem_image, Finset.mem_attach,
            true_and, Subtype.exists] at hop
          rcases hop with ⟨q, hq, j, hj, rfl⟩
          by_cases h1 : rep q = rep p ∧ j = a
          · exfalso
            rcases h1 with ⟨hqeq, hja⟩
            have hqp : q = p := hrep_inj q hq p hp hqeq
            subst hqp; subst hja
            exact ha (Finset.mem_of_mem_erase hj)
          · simp [h1]
    have hP_entry (u v : Fin n) :
        P u v =
          (if ∃ (h1 : s ≤ u.1 ∧ u.1 < e) (p : Fin (e - s) → ZMod 2),
              p ∈ P_ne ∧ v = rep p ∧ p ⟨u.1 - s, by omega⟩ = 1 then 1 else 0) +
          (if ∃ (h1 : s ≤ v.1 ∧ v.1 < e) (p : Fin (e - s) → ZMod 2),
              p ∈ P_ne ∧ u = rep p ∧ p ⟨v.1 - s, by omega⟩ = 1 then 1 else 0) := by
      simp only [P, Matrix.sum_apply, Matrix.add_apply, Finset.sum_add_distrib]
      have hterm (x y : Fin n) :
          (∑ q ∈ czPairs, Matrix.single q.1 q.2 (1 : ZMod 2) x y) =
            if ∃ (h1 : s ≤ x.1 ∧ x.1 < e) (p : Fin (e - s) → ZMod 2),
              p ∈ P_ne ∧ y = rep p ∧ p ⟨x.1 - s, by omega⟩ = 1 then 1 else 0 := by
        by_cases hxy : (x, y) ∈ czPairs
        · have hex : ∃ (h1 : s ≤ x.1 ∧ x.1 < e) (p : Fin (e - s) → ZMod 2),
              p ∈ P_ne ∧ y = rep p ∧ p ⟨x.1 - s, by omega⟩ = 1 := by
            simp only [czPairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
              Finset.mem_univ, true_and, Prod.mk.injEq] at hxy
            rcases hxy with ⟨p, hp, k, hpk, hkx, hpy⟩
            have hxs : s ≤ x.1 ∧ x.1 < e := by
              have hval := congrArg Fin.val hkx; dsimp only at hval; omega
            refine ⟨hxs, p, hp, hpy.symm, ?_⟩
            have hkeq : (⟨x.1 - s, by omega⟩ : Fin (e - s)) = k := Fin.ext (by
              have hval := congrArg Fin.val hkx
              dsimp only at hval ⊢
              omega)
            rw [hkeq, hpk]
          rw [ite_eq_left hex, Finset.sum_eq_single (x, y)]
          · simp
          · intro q _ hqne
            by_cases h : q.1 = x ∧ q.2 = y
            · exact absurd (Prod.ext h.1 h.2) hqne
            · simp [h]
          · intro hnot; exact absurd hxy hnot
        · have hnex : ¬∃ (h1 : s ≤ x.1 ∧ x.1 < e) (p : Fin (e - s) → ZMod 2),
              p ∈ P_ne ∧ y = rep p ∧ p ⟨x.1 - s, by omega⟩ = 1 := by
            rintro ⟨h1, p, hp, rfl, hpk⟩
            apply hxy
            simp only [czPairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
              Finset.mem_univ, true_and, Prod.mk.injEq]
            exact ⟨p, hp, ⟨x.1 - s, by omega⟩, hpk, Fin.ext (by dsimp; omega), rfl⟩
          rw [ite_eq_right hnex]
          refine Finset.sum_eq_zero fun q hq ↦ ?_
          by_cases h : q.1 = x ∧ q.2 = y
          · have hqeq : q = (x, y) := Prod.ext h.1 h.2
            exact absurd (hqeq ▸ hq) hxy
          · simp [h]
      rw [hterm u v]
      congr 1
      have hswap : (∑ q ∈ czPairs, Matrix.single q.2 q.1 (1 : ZMod 2) u v) =
          ∑ q ∈ czPairs, Matrix.single q.1 q.2 (1 : ZMod 2) v u := by
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        simp [Matrix.single_apply, and_comm]
      rw [hswap, hterm v u]
    have hP_lt_ge (u v : Fin n) (hu : s ≤ u.1 ∧ u.1 < e) (hv : e ≤ v.1) :
        P u v = if ∃ p ∈ P_ne, v = rep p ∧ p ⟨u.1 - s, by omega⟩ = 1 then 1 else 0 := by
      rw [hP_entry]
      have h2 : ¬∃ (h1 : s ≤ v.1 ∧ v.1 < e) (p : Fin (e - s) → ZMod 2),
          p ∈ P_ne ∧ u = rep p ∧ p ⟨v.1 - s, by omega⟩ = 1 := by
        rintro ⟨h1, _⟩; omega
      rw [ite_eq_right h2, add_zero]
      exact if_congr ⟨fun ⟨_, p, hp⟩ ↦ ⟨p, hp⟩, fun ⟨p, hp⟩ ↦ ⟨hu, p, hp⟩⟩ rfl rfl
    have hP_sym (u v : Fin n) : P u v = P v u := by
      rw [hP_entry u v, hP_entry v u, add_comm]
    have hP_same_hi (u v : Fin n) (hu : e ≤ u.1) (hv : e ≤ v.1) : P u v = 0 := by
      rw [hP_entry]
      have h1 : ¬∃ (h : s ≤ u.1 ∧ u.1 < e) (p : Fin (e - s) → ZMod 2),
          p ∈ P_ne ∧ v = rep p ∧ p ⟨u.1 - s, by omega⟩ = 1 := by rintro ⟨h, _⟩; omega
      have h2 : ¬∃ (h : s ≤ v.1 ∧ v.1 < e) (p : Fin (e - s) → ZMod 2),
          p ∈ P_ne ∧ u = rep p ∧ p ⟨v.1 - s, by omega⟩ = 1 := by rintro ⟨h, _⟩; omega
      rw [ite_eq_right h1, ite_eq_right h2, add_zero]
    have hP_same_lo (u v : Fin n) (hu : u.1 < e) (hv : v.1 < e) : P u v = 0 := by
      rw [hP_entry]
      have h1 : ¬∃ (h : s ≤ u.1 ∧ u.1 < e) (p : Fin (e - s) → ZMod 2),
          p ∈ P_ne ∧ v = rep p ∧ p ⟨u.1 - s, by omega⟩ = 1 := by
        rintro ⟨_, p, hp, rfl, _⟩; have := hrep_ge p hp; omega
      have h2 : ¬∃ (h : s ≤ v.1 ∧ v.1 < e) (p : Fin (e - s) → ZMod 2),
          p ∈ P_ne ∧ u = rep p ∧ p ⟨v.1 - s, by omega⟩ = 1 := by
        rintro ⟨_, p, hp, rfl, _⟩; have := hrep_ge p hp; omega
      rw [ite_eq_right h1, ite_eq_right h2, add_zero]
    have hP_lt_s (u v : Fin n) (hu : u.1 < s) : P u v = 0 := by
      rw [hP_entry]
      have h1 : ¬∃ (h : s ≤ u.1 ∧ u.1 < e) (p : Fin (e - s) → ZMod 2),
          p ∈ P_ne ∧ v = rep p ∧ p ⟨u.1 - s, by omega⟩ = 1 := by rintro ⟨h, _⟩; omega
      have h2 : ¬∃ (h : s ≤ v.1 ∧ v.1 < e) (p : Fin (e - s) → ZMod 2),
          p ∈ P_ne ∧ u = rep p ∧ p ⟨v.1 - s, by omega⟩ = 1 := by
        rintro ⟨_, p, hp, rfl, _⟩; have := hrep_ge p hp; omega
      rw [ite_eq_right h1, ite_eq_right h2, add_zero]
    have hblock (a b : Fin n) (ha : s ≤ a.1 ∧ a.1 < e) (hb : e ≤ b.1) :
        (Eᵀ * P * E) a b = M a b := by
      rw [Matrix.mul_apply]
      have hleft (v : Fin n) : (Eᵀ * P) a v = P a v := by
        rw [Matrix.mul_apply, Finset.sum_eq_single a]
        · simp [Matrix.transpose_apply, hE_lt a a ha.2]
        · intro u _ hua
          simp [Matrix.transpose_apply, hE_lt u a ha.2, hua]
        · simp
      simp_rw [hleft]
      by_cases hpat0 : pat b = 0
      · have hMab : M a b = 0 := by
          have hk := congrFun hpat0 ⟨a.1 - s, by omega⟩
          have hidx : (⟨s + (a.1 - s), by omega⟩ : Fin n) = a := Fin.ext (by dsimp; omega)
          simpa only [pat, hidx, Pi.zero_apply] using hk
        rw [hMab]
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        by_cases hve : e ≤ v.1
        · rw [hP_lt_ge a v ha hve]
          split_ifs with hv
          · rcases hv with ⟨p, hp, rfl, _⟩
            rw [hE_rep p hp b]
            have hnot : b ∉ fiber p := by
              simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, hpat0]
              rintro ⟨_, hp0⟩
              exact (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).1 hp0.symm
            simp [hnot]
          · simp
        · rw [hP_same_lo a v ha.2 (by omega), zero_mul]
      · have hp_mem : pat b ∈ P_ne :=
          Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hpat0, Finset.mem_univ _⟩,
            ⟨b, by simp [fiber, hb]⟩⟩
        rw [Finset.sum_eq_single (rep (pat b))]
        · rw [hE_rep (pat b) hp_mem b, ite_eq_left (by simp [fiber, hb]), mul_one,
            hP_lt_ge a (rep (pat b)) ha (hrep_ge _ hp_mem)]
          have hiff : (∃ p ∈ P_ne, rep (pat b) = rep p ∧ p ⟨a.1 - s, by omega⟩ = 1) ↔
              M a b = 1 := by
            have hidx : (⟨s + (a.1 - s), by omega⟩ : Fin n) = a := Fin.ext (by dsimp; omega)
            constructor
            · rintro ⟨p, hp, hreq, hpa⟩
              have hpeq : pat b = p := hrep_inj (pat b) hp_mem p hp hreq
              rw [← hpeq] at hpa
              simpa only [pat, hidx] using hpa
            · intro h1
              refine ⟨pat b, hp_mem, rfl, ?_⟩
              simpa only [pat, hidx] using h1
          rw [if_congr hiff rfl rfl]
          rcases zmod2_eq_zero_or_one (M a b) with hM | hM <;> simp [hM]
        · intro v _ hvne
          by_cases hve : e ≤ v.1
          · rw [hP_lt_ge a v ha hve]
            split_ifs with hv
            · rcases hv with ⟨p, hp, rfl, _⟩
              rw [hE_rep p hp b]
              have hnot : b ∉ fiber p := by
                simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
                rintro ⟨_, hpb⟩
                exact hvne (by rw [hpb])
              simp [hnot]
            · simp
          · rw [hP_same_lo a v ha.2 (by omega), zero_mul]
        · simp
    ext a b
    change (Eᵀ * P * E) a b = _
    rw [Matrix.of_apply]
    by_cases ha1 : s ≤ a.1 ∧ a.1 < e
    · by_cases hb1 : e ≤ b.1
      · rw [ite_eq_left (Or.inl ⟨ha1.1, ha1.2, hb1⟩), hblock a b ha1 hb1]
      · rw [ite_eq_right (by omega), Matrix.mul_apply]
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        rw [hE_lt v b (by omega)]
        split_ifs with hvb
        · subst hvb
          rw [mul_one, Matrix.mul_apply]
          refine Finset.sum_eq_zero fun u _ ↦ ?_
          rw [Matrix.transpose_apply, hE_lt u a ha1.2]
          split_ifs with hua
          · subst hua; rw [hP_same_lo u v ha1.2 (by omega), mul_zero]
          · simp
        · simp
    · by_cases ha2 : e ≤ a.1
      · by_cases hb2 : s ≤ b.1 ∧ b.1 < e
        · rw [ite_eq_left (Or.inr ⟨ha2, hb2.1, hb2.2⟩)]
          have hsymEPE : (Eᵀ * P * E)ᵀ = Eᵀ * P * E := by
            rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
              show Pᵀ = P from by ext u v; exact hP_sym v u, Matrix.mul_assoc]
          have h1 : (Eᵀ * P * E) a b = (Eᵀ * P * E) b a := by
            conv_lhs => rw [← hsymEPE]
            rfl
          rw [h1, hblock b a hb2 ha2]
          conv_rhs => rw [← hMsym]
          rfl
        · rw [ite_eq_right (by omega), Matrix.mul_apply]
          refine Finset.sum_eq_zero fun v _ ↦ ?_
          by_cases hve : e ≤ v.1
          · rw [Matrix.mul_apply]
            have h0 : ∑ u : Fin n, Eᵀ a u * P u v = 0 := by
              refine Finset.sum_eq_zero fun u _ ↦ ?_
              by_cases hue : e ≤ u.1
              · rw [hP_same_hi u v hue hve, mul_zero]
              · rw [Matrix.transpose_apply, hE_ge_lt u a (by omega) ha2, zero_mul]
            rw [h0, zero_mul]
          · by_cases hbe : e ≤ b.1
            · rw [hE_ge_lt v b (by omega) hbe, mul_zero]
            · rw [hE_lt v b (by omega)]
              split_ifs with hvb
              · subst hvb
                have hvs : v.1 < s := by omega
                rw [Matrix.mul_apply]
                have h0 : ∑ u : Fin n, Eᵀ a u * P u v = 0 := by
                  refine Finset.sum_eq_zero fun u _ ↦ ?_
                  rw [hP_sym u v, hP_lt_s v u hvs, mul_zero]
                rw [h0, zero_mul]
              · simp
      · have has : a.1 < s := by omega
        rw [ite_eq_right (by omega), Matrix.mul_apply]
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        rw [Matrix.mul_apply]
        have h0 : ∑ u : Fin n, Eᵀ a u * P u v = 0 := by
          refine Finset.sum_eq_zero fun u _ ↦ ?_
          rw [Matrix.transpose_apply, hE_lt u a (by omega)]
          split_ifs with hua
          · subst hua; rw [hP_lt_s u v has, mul_zero]
          · simp
        rw [h0, zero_mul]

/-- Four-Russians Phase/CZ synthesis for any symmetric matrix `M ∈ Sym(n, 𝔽₂)` in at most
`n + (n / m + 1) * (2 * n + 3 * m * 2 ^ m + 3 * m ^ 2)` gates. -/
private theorem exists_phaseCircuit {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (hMsym : Mᵀ = M) (m : ℕ) (hm : 0 < m) :
    ∃ C : Circuit n,
      C.IsOver cliffordGateSet ∧
      C.length ≤ n + (n / m + 1) * (2 * n + 3 * m * 2 ^ m + 3 * m ^ 2) ∧
      sympOfCircuit C = phaseSymp M := by
  classical
  let B (b : ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) :=
    let s := min (b * m) n
    let e := min ((b + 1) * m) n
    Matrix.of fun a c ↦
      if ((s ≤ a.1 ∧ a.1 < e ∧ s ≤ c.1 ∧ c.1 < e ∧ a ≠ c) ∨
          (s ≤ a.1 ∧ a.1 < e ∧ e ≤ c.1) ∨ (e ≤ a.1 ∧ s ≤ c.1 ∧ c.1 < e)) then M a c else 0
  have hblock_circ (b : ℕ) :
      ∃ C : Circuit n,
        C.IsOver cliffordGateSet ∧
        C.length ≤ 2 * n + 3 * m * 2 ^ m + 3 * m ^ 2 ∧
        sympOfCircuit C = phaseSymp (B b) := by
    set s := min (b * m) n
    set e := min ((b + 1) * m) n
    have hbm : (b + 1) * m = b * m + m := by ring
    have hse : s ≤ e := min_le_min_right n (by omega)
    have hen : e ≤ n := min_le_right _ _
    have hw : e - s ≤ m := by simp only [s, e, hbm]; omega
    obtain ⟨C_inter, hC_inter, hlen_inter, hsymp_inter⟩ :=
      exists_interBlock_phaseCircuit M hMsym s e hse hen
    let intraPairs : Finset (Fin n × Fin n) :=
      ((Finset.univ.filter fun a : Fin n ↦ s ≤ a.1 ∧ a.1 < e) ×ˢ
        (Finset.univ.filter fun c : Fin n ↦ s ≤ c.1 ∧ c.1 < e)).filter
        fun p ↦ p.1.1 < p.2.1 ∧ M p.1 p.2 = 1
    have hintra_ne : ∀ p ∈ intraPairs, p.1 ≠ p.2 := fun p hp ↦ by
      simp only [intraPairs, Finset.mem_filter] at hp
      intro heq; rw [heq] at hp; exact lt_irrefl _ hp.2.1
    have hintra_card : intraPairs.card ≤ m ^ 2 := by
      have hcard_block : (Finset.univ.filter fun a : Fin n ↦ s ≤ a.1 ∧ a.1 < e).card ≤ m := by
        have hsub : (Finset.univ.filter fun a : Fin n ↦ s ≤ a.1 ∧ a.1 < e) ⊆
            (Finset.Ico s e).attach.image fun x ↦ ⟨x.1, by
              have := (Finset.mem_Ico.mp x.2).2; omega⟩ := by
          intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
          refine Finset.mem_image.mpr ⟨⟨a.1, Finset.mem_Ico.mpr ha⟩, Finset.mem_attach _ _, rfl⟩
        calc (Finset.univ.filter fun a : Fin n ↦ s ≤ a.1 ∧ a.1 < e).card
            ≤ ((Finset.Ico s e).attach.image _).card := Finset.card_le_card hsub
          _ ≤ (Finset.Ico s e).attach.card := Finset.card_image_le
          _ = (Finset.Ico s e).card := Finset.card_attach
          _ = e - s := Nat.card_Ico s e
          _ ≤ m := hw
      calc intraPairs.card
          ≤ ((Finset.univ.filter fun a : Fin n ↦ s ≤ a.1 ∧ a.1 < e).product
              (Finset.univ.filter fun c : Fin n ↦ s ≤ c.1 ∧ c.1 < e)).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = (Finset.univ.filter fun a : Fin n ↦ s ≤ a.1 ∧ a.1 < e).card *
              (Finset.univ.filter fun c : Fin n ↦ s ≤ c.1 ∧ c.1 < e).card :=
            Finset.card_product _ _
        _ ≤ m * m := Nat.mul_le_mul hcard_block hcard_block
        _ = m ^ 2 := (sq m).symm
    obtain ⟨C_intra, hC_intra, hlen_intra, hsymp_intra⟩ :=
      exists_czList_circuit intraPairs hintra_ne
    have hover : Circuit.IsOver cliffordGateSet (C_intra ++ C_inter) := fun g hg ↦ by
      rcases List.mem_append.mp hg with h | h
      · exact hC_intra g h
      · exact hC_inter g h
    refine ⟨C_intra ++ C_inter, hover, ?_, ?_⟩
    · rw [List.length_append, hlen_intra]
      have hpow : (e - s) * 2 ^ (e - s) ≤ m * 2 ^ m :=
        Nat.mul_le_mul hw (Nat.pow_le_pow_right (by decide) hw)
      have h3a : 3 * (e - s) * 2 ^ (e - s) = 3 * ((e - s) * 2 ^ (e - s)) := by ring
      have h3b : 3 * m * 2 ^ m = 3 * (m * 2 ^ m) := by ring
      omega
    · rw [sympOfCircuit_append hC_intra hC_inter, hsymp_inter, hsymp_intra, phaseSymp_mul]
      congr 1
      ext a c
      simp only [B, Matrix.add_apply, Matrix.of_apply, Matrix.sum_apply, Finset.sum_add_distrib]
      have hsum1 (x y : Fin n) :
          (∑ p ∈ intraPairs, Matrix.single p.1 p.2 (1 : ZMod 2) x y) =
            if s ≤ x.1 ∧ x.1 < e ∧ s ≤ y.1 ∧ y.1 < e ∧ x.1 < y.1 ∧ M x y = 1 then 1 else 0 := by
        by_cases hxy : (x, y) ∈ intraPairs
        · have hc : s ≤ x.1 ∧ x.1 < e ∧ s ≤ y.1 ∧ y.1 < e ∧ x.1 < y.1 ∧ M x y = 1 := by
            simp only [intraPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
              true_and] at hxy
            exact ⟨hxy.1.1.1, hxy.1.1.2, hxy.1.2.1, hxy.1.2.2, hxy.2.1, hxy.2.2⟩
          rw [ite_eq_left hc, Finset.sum_eq_single (x, y)]
          · simp
          · intro p _ hpne
            by_cases h : p.1 = x ∧ p.2 = y
            · exact absurd (Prod.ext h.1 h.2) hpne
            · simp [h]
          · intro hnot; exact absurd hxy hnot
        · have hc : ¬(s ≤ x.1 ∧ x.1 < e ∧ s ≤ y.1 ∧ y.1 < e ∧ x.1 < y.1 ∧ M x y = 1) := by
            rintro ⟨h1, h2, h3, h4, h5, h6⟩
            apply hxy
            simp [intraPairs, h1, h2, h3, h4, Fin.lt_def.mpr h5, h6]
          rw [ite_eq_right hc]
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          by_cases h : p.1 = x ∧ p.2 = y
          · have hpeq : p = (x, y) := Prod.ext h.1 h.2
            exact absurd (hpeq ▸ hp) hxy
          · simp [h]
      have hswap : (∑ p ∈ intraPairs, Matrix.single p.2 p.1 (1 : ZMod 2) a c) =
          ∑ p ∈ intraPairs, Matrix.single p.1 p.2 (1 : ZMod 2) c a := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp [Matrix.single_apply, and_comm]
      rw [hswap, hsum1 a c, hsum1 c a]
      have hMac : M c a = M a c := by
        conv_lhs => rw [← hMsym]
        rfl
      rw [hMac]
      by_cases h_in : s ≤ a.1 ∧ a.1 < e ∧ s ≤ c.1 ∧ c.1 < e ∧ a ≠ c
      · have h_ninter : ¬((s ≤ a.1 ∧ a.1 < e ∧ e ≤ c.1) ∨ (e ≤ a.1 ∧ s ≤ c.1 ∧ c.1 < e)) := by
          omega
        rw [ite_eq_right h_ninter, zero_add, ite_eq_left (Or.inl h_in)]
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h_in.2.2.2.2) with hlt | hgt
        · have hgt' : ¬(c.1 < a.1) := by omega
          simp only [h_in.1, h_in.2.1, h_in.2.2.1, h_in.2.2.2.1, hlt, hgt', true_and, false_and,
            ite_false, add_zero]
          rcases zmod2_eq_zero_or_one (M a c) with hM | hM <;> simp [hM]
        · have hlt' : ¬(a.1 < c.1) := by omega
          simp only [h_in.1, h_in.2.1, h_in.2.2.1, h_in.2.2.2.1, hgt, hlt', true_and, false_and,
            ite_false, zero_add]
          rcases zmod2_eq_zero_or_one (M a c) with hM | hM <;> simp [hM]
      · have h1 : ¬(s ≤ a.1 ∧ a.1 < e ∧ s ≤ c.1 ∧ c.1 < e ∧ a.1 < c.1 ∧ M a c = 1) := by
          rintro ⟨h1, h2, h3, h4, h5, _⟩
          exact h_in ⟨h1, h2, h3, h4, fun heq ↦ by rw [heq] at h5; exact lt_irrefl _ h5⟩
        have h2 : ¬(s ≤ c.1 ∧ c.1 < e ∧ s ≤ a.1 ∧ a.1 < e ∧ c.1 < a.1 ∧ M a c = 1) := by
          rintro ⟨h1, h2, h3, h4, h5, _⟩
          exact h_in ⟨h3, h4, h1, h2, fun heq ↦ by rw [heq] at h5; exact lt_irrefl _ h5⟩
        rw [ite_eq_right h1, ite_eq_right h2, add_zero, add_zero]
        by_cases h_inter : (s ≤ a.1 ∧ a.1 < e ∧ e ≤ c.1) ∨ (e ≤ a.1 ∧ s ≤ c.1 ∧ c.1 < e)
        · rw [ite_eq_left h_inter, ite_eq_left (Or.inr h_inter)]
        · rw [ite_eq_right h_inter, ite_eq_right (not_or.mpr ⟨h_in, h_inter⟩)]
  have hsum_blocks : ∀ k : ℕ,
      ∃ C : Circuit n,
        C.IsOver cliffordGateSet ∧
        C.length ≤ k * (2 * n + 3 * m * 2 ^ m + 3 * m ^ 2) ∧
        sympOfCircuit C = phaseSymp (∑ b ∈ Finset.range k, B b) := by
    intro k
    induction k with
    | zero =>
      refine ⟨[], fun _ h ↦ absurd h List.not_mem_nil, by simp, ?_⟩
      simp [sympOfCircuit_nil, phaseSymp_zero]
    | succ k ih =>
      obtain ⟨C₁, hC₁, hlen₁, hsymp₁⟩ := ih
      obtain ⟨C₂, hC₂, hlen₂, hsymp₂⟩ := hblock_circ k
      have hover : Circuit.IsOver cliffordGateSet (C₁ ++ C₂) := fun g hg ↦ by
        rcases List.mem_append.mp hg with h | h
        · exact hC₁ g h
        · exact hC₂ g h
      refine ⟨C₁ ++ C₂, hover, ?_, ?_⟩
      · rw [List.length_append]
        have : (k + 1) * (2 * n + 3 * m * 2 ^ m + 3 * m ^ 2) =
            k * (2 * n + 3 * m * 2 ^ m + 3 * m ^ 2) + (2 * n + 3 * m * 2 ^ m + 3 * m ^ 2) := by
          ring
        omega
      · rw [sympOfCircuit_append hC₁ hC₂, hsymp₂, hsymp₁, phaseSymp_mul,
          Finset.sum_range_succ, add_comm]
  obtain ⟨C_diag, hC_diag, hlen_diag, hsymp_diag⟩ := exists_diag_phaseCircuit (fun i ↦ M i i)
  obtain ⟨C_off, hC_off, hlen_off, hsymp_off⟩ := hsum_blocks (n / m + 1)
  have hover : Circuit.IsOver cliffordGateSet (C_diag ++ C_off) := fun g hg ↦ by
    rcases List.mem_append.mp hg with h | h
    · exact hC_diag g h
    · exact hC_off g h
  refine ⟨C_diag ++ C_off, hover, ?_, ?_⟩
  · rw [List.length_append]; omega
  · rw [sympOfCircuit_append hC_diag hC_off, hsymp_off, hsymp_diag, phaseSymp_mul]
    congr 1
    ext a c
    rw [Matrix.add_apply, Matrix.sum_apply]
    by_cases hac : a = c
    · subst hac
      have h0 : ∑ b ∈ Finset.range (n / m + 1), B b a a = 0 := by
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        simp only [B, Matrix.of_apply]
        have hcond : ¬((min (b * m) n ≤ a.1 ∧ a.1 < min ((b + 1) * m) n ∧
            min (b * m) n ≤ a.1 ∧ a.1 < min ((b + 1) * m) n ∧ a ≠ a) ∨
            (min (b * m) n ≤ a.1 ∧ a.1 < min ((b + 1) * m) n ∧ min ((b + 1) * m) n ≤ a.1) ∨
            (min ((b + 1) * m) n ≤ a.1 ∧ min (b * m) n ≤ a.1 ∧ a.1 < min ((b + 1) * m) n)) := by
          omega
        exact ite_eq_right hcond
      rw [h0, zero_add, Matrix.diagonal_apply_eq]
    · rw [Matrix.diagonal_apply_ne _ hac, add_zero]
      set b₀ := min a.1 c.1 / m
      have hb₀_lt : b₀ < n / m + 1 := by
        have hle : min a.1 c.1 < n := lt_of_le_of_lt (min_le_left _ _) a.2
        have : b₀ ≤ n / m := Nat.div_le_div_right (le_of_lt hle)
        omega
      have hb₀_lo : b₀ * m ≤ min a.1 c.1 := Nat.div_mul_le_self _ m
      have hb₀_hi : min a.1 c.1 < (b₀ + 1) * m := by
        have hlt : min a.1 c.1 < b₀ * m + m := Nat.lt_div_mul_add hm (a := min a.1 c.1)
        nlinarith
      rw [Finset.sum_eq_single b₀]
      · simp only [B, Matrix.of_apply]
        have hcond : (min (b₀ * m) n ≤ a.1 ∧ a.1 < min ((b₀ + 1) * m) n ∧
            min (b₀ * m) n ≤ c.1 ∧ c.1 < min ((b₀ + 1) * m) n ∧ a ≠ c) ∨
            (min (b₀ * m) n ≤ a.1 ∧ a.1 < min ((b₀ + 1) * m) n ∧ min ((b₀ + 1) * m) n ≤ c.1) ∨
            (min ((b₀ + 1) * m) n ≤ a.1 ∧ min (b₀ * m) n ≤ c.1 ∧ c.1 < min ((b₀ + 1) * m) n) := by
          have ha2 := a.2; have hc2 := c.2
          rcases le_total a.1 c.1 with hle | hle
          · have hmin : min a.1 c.1 = a.1 := min_eq_left hle
            rw [hmin] at hb₀_lo hb₀_hi
            by_cases hc_in : c.1 < min ((b₀ + 1) * m) n
            · exact Or.inl ⟨by omega, by omega, by omega, hc_in, hac⟩
            · exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
          · have hmin : min a.1 c.1 = c.1 := min_eq_right hle
            rw [hmin] at hb₀_lo hb₀_hi
            by_cases ha_in : a.1 < min ((b₀ + 1) * m) n
            · exact Or.inl ⟨by omega, ha_in, by omega, by omega, hac⟩
            · exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)
        exact ite_eq_left hcond
      · intro b _ hne
        simp only [B, Matrix.of_apply]
        have hcond : ¬((min (b * m) n ≤ a.1 ∧ a.1 < min ((b + 1) * m) n ∧
            min (b * m) n ≤ c.1 ∧ c.1 < min ((b + 1) * m) n ∧ a ≠ c) ∨
            (min (b * m) n ≤ a.1 ∧ a.1 < min ((b + 1) * m) n ∧ min ((b + 1) * m) n ≤ c.1) ∨
            (min ((b + 1) * m) n ≤ a.1 ∧ min (b * m) n ≤ c.1 ∧ c.1 < min ((b + 1) * m) n)) := by
          intro h
          apply hne
          have hlo : b * m ≤ min a.1 c.1 := by
            rcases h with ⟨h1, _, h3, _, _⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> omega
          have hhi : min a.1 c.1 < (b + 1) * m := by
            rcases h with ⟨_, h2, _, _, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, h3⟩ <;> omega
          have hdiv : min a.1 c.1 / m = b := by
            have h1 : b ≤ min a.1 c.1 / m := (Nat.le_div_iff_mul_le hm).mpr hlo
            have h2 : min a.1 c.1 / m < b + 1 := (Nat.div_lt_iff_lt_mul hm).mpr hhi
            omega
          exact hdiv.symm
        exact ite_eq_right hcond
      · intro hnot; exact absurd (Finset.mem_range.mpr hb₀_lt) hnot

/-! ### Bruhat assembly and `O(n² / log n)` Clifford circuit synthesis -/

private theorem exists_bruhat_circuit {n : ℕ} (S : Matrix.symplecticGroup (Fin n) (ZMod 2))
    (m : ℕ) (hm : 0 < m) :
    ∃ C : Circuit n,
      C.IsOver cliffordGateSet ∧
      C.length ≤ 5 * n + (n / m + 1) * (6 * n + 2 * m + 8 * m * 2 ^ m + 6 * m ^ 2) ∧
      sympOfCircuit C = S.1 := by
  obtain ⟨T, hD₁_unit⟩ := exists_hadamardSubset_invertible_block S
  let S₁ : Matrix.symplecticGroup (Fin n) (ZMod 2) :=
    ⟨sympHLayer T, sympHLayer_mem_symplecticGroup T⟩ * S
  set A₁ := S₁.1.toBlocks₁₁
  set C₁ := S₁.1.toBlocks₁₂
  set B₁ := S₁.1.toBlocks₂₁
  set D₁ := S₁.1.toBlocks₂₂
  have hS₁_eq : S₁.1 = Matrix.fromBlocks A₁ C₁ B₁ D₁ := (Matrix.fromBlocks_toBlocks S₁.1).symm
  obtain ⟨hD₁C₁, hD₁A₁, hD₁B₁⟩ := symplectic_block_relations S₁
  have hD₁_inv_left : D₁⁻¹ * D₁ = 1 := Matrix.nonsing_inv_mul D₁ hD₁_unit
  have hD₁_inv_right : D₁ * D₁⁻¹ = 1 := Matrix.mul_nonsing_inv D₁ hD₁_unit
  have hD₁t_inv_left : (D₁⁻¹)ᵀ * D₁ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hD₁_inv_right, Matrix.transpose_one]
  have hD₁t_inv_right : D₁ᵀ * (D₁⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hD₁_inv_left, Matrix.transpose_one]
  set M₁ : Matrix (Fin n) (Fin n) (ZMod 2) := C₁ * D₁⁻¹
  have hM₁_sym : M₁ᵀ = M₁ := by
    have hmul : D₁ᵀ * M₁ᵀ * D₁ = D₁ᵀ * M₁ * D₁ := by
      calc D₁ᵀ * (C₁ * D₁⁻¹)ᵀ * D₁
          = (D₁ᵀ * (D₁⁻¹)ᵀ) * C₁ᵀ * D₁ := by
              rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = C₁ᵀ * D₁ := by rw [hD₁t_inv_right, Matrix.one_mul]
        _ = D₁ᵀ * C₁ := hD₁C₁.symm
        _ = D₁ᵀ * (C₁ * (D₁⁻¹ * D₁)) := by rw [hD₁_inv_left, Matrix.mul_one]
        _ = D₁ᵀ * (C₁ * D₁⁻¹) * D₁ := by simp only [Matrix.mul_assoc]
    calc M₁ᵀ = (D₁⁻¹)ᵀ * (D₁ᵀ * M₁ᵀ * D₁) * D₁⁻¹ := by
          simp only [← Matrix.mul_assoc, hD₁t_inv_left, Matrix.one_mul]
          rw [Matrix.mul_assoc, hD₁_inv_right, Matrix.mul_one]
      _ = (D₁⁻¹)ᵀ * (D₁ᵀ * M₁ * D₁) * D₁⁻¹ := by rw [hmul]
      _ = M₁ := by
          simp only [← Matrix.mul_assoc, hD₁t_inv_left, Matrix.one_mul]
          rw [Matrix.mul_assoc, hD₁_inv_right, Matrix.mul_one]
  set M₂ : Matrix (Fin n) (Fin n) (ZMod 2) := D₁⁻¹ * B₁
  have hM₂_sym : M₂ᵀ = M₂ := by
    have hmul : D₁ * M₂ᵀ * D₁ᵀ = D₁ * M₂ * D₁ᵀ := by
      calc D₁ * (D₁⁻¹ * B₁)ᵀ * D₁ᵀ
          = D₁ * B₁ᵀ * ((D₁⁻¹)ᵀ * D₁ᵀ) := by
              rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = D₁ * B₁ᵀ := by rw [hD₁t_inv_left, Matrix.mul_one]
        _ = B₁ * D₁ᵀ := hD₁B₁
        _ = (D₁ * D₁⁻¹) * B₁ * D₁ᵀ := by rw [hD₁_inv_right, Matrix.one_mul]
        _ = D₁ * (D₁⁻¹ * B₁) * D₁ᵀ := by simp only [Matrix.mul_assoc]
    calc M₂ᵀ = D₁⁻¹ * (D₁ * M₂ᵀ * D₁ᵀ) * (D₁⁻¹)ᵀ := by
          simp only [← Matrix.mul_assoc, hD₁_inv_left, Matrix.one_mul]
          rw [Matrix.mul_assoc, hD₁t_inv_right, Matrix.mul_one]
      _ = D₁⁻¹ * (D₁ * M₂ * D₁ᵀ) * (D₁⁻¹)ᵀ := by rw [hmul]
      _ = M₂ := by
          simp only [← Matrix.mul_assoc, hD₁_inv_left, Matrix.one_mul]
          rw [Matrix.mul_assoc, hD₁t_inv_right, Matrix.mul_one]
  have hA₂ : A₁ + M₁ * B₁ = (D₁⁻¹)ᵀ := by
    have hmul : D₁ᵀ * (A₁ + M₁ * B₁) = 1 := by
      calc D₁ᵀ * (A₁ + C₁ * D₁⁻¹ * B₁)
          = D₁ᵀ * A₁ + (D₁ᵀ * C₁) * D₁⁻¹ * B₁ := by
              rw [Matrix.mul_add]; simp only [Matrix.mul_assoc]
        _ = D₁ᵀ * A₁ + (C₁ᵀ * D₁) * D₁⁻¹ * B₁ := by rw [hD₁C₁]
        _ = D₁ᵀ * A₁ + C₁ᵀ * (D₁ * D₁⁻¹) * B₁ := by simp only [Matrix.mul_assoc]
        _ = D₁ᵀ * A₁ + C₁ᵀ * B₁ := by rw [hD₁_inv_right, Matrix.mul_one]
        _ = 1 := hD₁A₁
    calc A₁ + M₁ * B₁ = (D₁⁻¹)ᵀ * (D₁ᵀ * (A₁ + M₁ * B₁)) := by
          rw [← Matrix.mul_assoc, hD₁t_inv_left, Matrix.one_mul]
      _ = (D₁⁻¹)ᵀ := by rw [hmul, Matrix.mul_one]
  have hfactor :
      sympHLayer T * phaseSymp M₁ * Matrix.fromBlocks (D₁⁻¹)ᵀ 0 0 D₁ *
          Matrix.J (Fin n) (ZMod 2) * phaseSymp M₂ * Matrix.J (Fin n) (ZMod 2) = S.1 := by
    have hJ : Matrix.J (Fin n) (ZMod 2) * phaseSymp M₂ * Matrix.J (Fin n) (ZMod 2) =
        Matrix.fromBlocks 1 0 M₂ 1 := by
      rw [J_zmod2_eq_fromBlocks, phaseSymp, Matrix.fromBlocks_multiply,
        Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul,
        add_zero, zero_add]
    have hprod : phaseSymp M₁ * Matrix.fromBlocks (D₁⁻¹)ᵀ 0 0 D₁ * Matrix.fromBlocks 1 0 M₂ 1 =
        S₁.1 := by
      rw [phaseSymp, hS₁_eq, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul,
        add_zero, zero_add]
      congr 1
      · calc (D₁⁻¹)ᵀ + M₁ * D₁ * M₂
            = (A₁ + M₁ * B₁) + (C₁ * (D₁⁻¹ * D₁)) * (D₁⁻¹ * B₁) := by
                rw [← hA₂]; simp only [M₁, M₂, Matrix.mul_assoc]
          _ = A₁ + M₁ * B₁ + M₁ * B₁ := by
                rw [hD₁_inv_left, Matrix.mul_one]; simp only [M₁, Matrix.mul_assoc]
          _ = A₁ := mat_add_cancel_right _ _
      · calc M₁ * D₁ = C₁ * (D₁⁻¹ * D₁) := by simp only [M₁, Matrix.mul_assoc]
          _ = C₁ := by rw [hD₁_inv_left, Matrix.mul_one]
      · calc D₁ * M₂ = (D₁ * D₁⁻¹) * B₁ := by simp only [M₂, Matrix.mul_assoc]
          _ = B₁ := by rw [hD₁_inv_right, Matrix.one_mul]
    calc sympHLayer T * phaseSymp M₁ * Matrix.fromBlocks (D₁⁻¹)ᵀ 0 0 D₁ *
            Matrix.J (Fin n) (ZMod 2) * phaseSymp M₂ * Matrix.J (Fin n) (ZMod 2)
        = sympHLayer T * (phaseSymp M₁ * Matrix.fromBlocks (D₁⁻¹)ᵀ 0 0 D₁ *
            (Matrix.J (Fin n) (ZMod 2) * phaseSymp M₂ * Matrix.J (Fin n) (ZMod 2))) := by
          simp only [Matrix.mul_assoc]
      _ = sympHLayer T * S₁.1 := by rw [hJ, hprod]
      _ = (sympHLayer T * sympHLayer T) * S.1 := by
          simp only [S₁, Submonoid.coe_mul, Matrix.mul_assoc]
      _ = S.1 := by rw [sympHLayer_mul_self, Matrix.one_mul]
  obtain ⟨C_M₂, hC_M₂, hlen_M₂, hsymp_M₂⟩ := exists_phaseCircuit M₂ hM₂_sym m hm
  obtain ⟨C_D₁, hC_D₁, hlen_D₁, hsymp_D₁⟩ := exists_cnotCircuit D₁ hD₁_unit m hm
  obtain ⟨C_M₁, hC_M₁, hlen_M₁, hsymp_M₁⟩ := exists_phaseCircuit M₁ hM₁_sym m hm
  set C := hAll n ++ C_M₂ ++ hAll n ++ C_D₁ ++ C_M₁ ++ hLayer T
  have h1 : Circuit.IsOver cliffordGateSet (hAll n ++ C_M₂) := fun g hg ↦ by
    rcases List.mem_append.mp hg with h | h
    · exact hAll_isOver n g h
    · exact hC_M₂ g h
  have h2 : Circuit.IsOver cliffordGateSet (hAll n ++ C_M₂ ++ hAll n) := fun g hg ↦ by
    rcases List.mem_append.mp hg with h | h
    · exact h1 g h
    · exact hAll_isOver n g h
  have h3 : Circuit.IsOver cliffordGateSet (hAll n ++ C_M₂ ++ hAll n ++ C_D₁) := fun g hg ↦ by
    rcases List.mem_append.mp hg with h | h
    · exact h2 g h
    · exact hC_D₁ g h
  have h4 : Circuit.IsOver cliffordGateSet (hAll n ++ C_M₂ ++ hAll n ++ C_D₁ ++ C_M₁) :=
      fun g hg ↦ by
    rcases List.mem_append.mp hg with h | h
    · exact h3 g h
    · exact hC_M₁ g h
  have hC : Circuit.IsOver cliffordGateSet C := fun g hg ↦ by
    rcases List.mem_append.mp hg with h | h
    · exact h4 g h
    · exact hLayer_isOver T g h
  refine ⟨C, hC, ?_, ?_⟩
  · simp only [C, List.length_append]
    have hL1 := hAll_length_le n
    have hL2 := hLayer_length_le T
    have hcomb : 2 * (n / m + 1) * (n + m + m * 2 ^ m) +
        (n / m + 1) * (2 * n + 3 * m * 2 ^ m + 3 * m ^ 2) +
        (n / m + 1) * (2 * n + 3 * m * 2 ^ m + 3 * m ^ 2) =
        (n / m + 1) * (6 * n + 2 * m + 8 * m * 2 ^ m + 6 * m ^ 2) := by ring
    omega
  · simp only [C]
    rw [sympOfCircuit_append h4 (hLayer_isOver T),
      sympOfCircuit_append h3 hC_M₁,
      sympOfCircuit_append h2 hC_D₁,
      sympOfCircuit_append h1 (hAll_isOver n),
      sympOfCircuit_append (hAll_isOver n) hC_M₂,
      sympOfCircuit_hLayer T, hsymp_M₁, hsymp_D₁, hsymp_M₂, sympOfCircuit_hAll n]
    simpa only [Matrix.mul_assoc] using hfactor

/-- Optimal Four-Russians block width `m = max 1 (⌊log₂ n⌋ / 2)`. -/
def synthesisBlockWidth (n : ℕ) : ℕ :=
  max 1 (Nat.log 2 n / 2)

/-- Compiles any symplectic matrix `S ∈ Sp(2n, 𝔽₂)` to an `{H, S, CNOT}` circuit with symplectic
representation `S` and `O(n² / log n)` gates. -/
noncomputable def synthClifford {n : ℕ} (S : Matrix.symplecticGroup (Fin n) (ZMod 2)) :
    Circuit n :=
  Classical.choose (exists_bruhat_circuit S (synthesisBlockWidth n) (by
    simp [synthesisBlockWidth]))

theorem synthClifford_isOver {n : ℕ} (S : Matrix.symplecticGroup (Fin n) (ZMod 2)) :
    (synthClifford S).IsOver cliffordGateSet :=
  (Classical.choose_spec (exists_bruhat_circuit S (synthesisBlockWidth n) (by
    simp [synthesisBlockWidth]))).1

theorem synthClifford_matrix_mem_cliffordGroup {n : ℕ}
    (S : Matrix.symplecticGroup (Fin n) (ZMod 2)) :
    (synthClifford S).matrix ∈ cliffordGroup n :=
  circuit_matrix_mem_cliffordGroup _ (synthClifford_isOver S)

theorem cliffordSymplectic_synthClifford {n : ℕ}
    (S : Matrix.symplecticGroup (Fin n) (ZMod 2)) :
    cliffordSymplectic n ⟨(synthClifford S).matrix, synthClifford_matrix_mem_cliffordGroup S⟩ =
      S := by
  apply Subtype.ext
  have h : sympOfCircuit (synthClifford S) = S.1 :=
    (Classical.choose_spec (exists_bruhat_circuit S (synthesisBlockWidth n) (by
      simp [synthesisBlockWidth]))).2.2
  rwa [sympOfCircuit_eq (synthClifford_isOver S)] at h

/-- The symplectic homomorphism `cliffordSymplectic n : cliffordGroup n →* Sp(2n, 𝔽₂)` is
surjective. -/
theorem cliffordSymplectic_surjective (n : ℕ) :
    Function.Surjective (cliffordSymplectic n) := fun S ↦
  ⟨⟨(synthClifford S).matrix, synthClifford_matrix_mem_cliffordGroup S⟩,
    cliffordSymplectic_synthClifford S⟩

private theorem nat_le_two_pow (k : ℕ) : k ≤ 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

/-- Explicit `O(n² / log n)` gate complexity bound for `synthClifford` (Aaronson–Gottesman 2004,
Patel–Markov–Hayes 2008), proved unconditionally for all `n ≥ 2` with constant `K = 2000`. -/
theorem synthClifford_length_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ S : Matrix.symplecticGroup (Fin n) (ZMod 2),
        ((synthClifford S).length : ℝ) ≤ K * ((n : ℝ) ^ 2 / Real.log n) := by
  refine ⟨2000, by norm_num, fun n hn S ↦ ?_⟩
  set m := synthesisBlockWidth n
  have hspec : (synthClifford S).length ≤
      5 * n + (n / m + 1) * (6 * n + 2 * m + 8 * m * 2 ^ m + 6 * m ^ 2) :=
    (Classical.choose_spec (exists_bruhat_circuit S m (by
      simp [m, synthesisBlockWidth]))).2.1
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog2_lt_one : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
    linarith
  by_cases hn16 : 16 ≤ n
  · have hlogn_ge4 : 4 ≤ Nat.log 2 n := by
      have : Nat.log 2 16 = 4 := by decide
      rw [← this]
      exact Nat.log_mono_right hn16
    have hm_eq : m = Nat.log 2 n / 2 := by
      simp only [m, synthesisBlockWidth]
      omega
    have hm_pos : 0 < m := by omega
    have h2m_le : 2 ^ (2 * m) ≤ n := by
      calc 2 ^ (2 * m) ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hm_le_pow : m ≤ 2 ^ m := nat_le_two_pow m
    have hm2m_le : m * 2 ^ m ≤ n := by
      calc m * 2 ^ m ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul_right _ hm_le_pow
        _ = 2 ^ (2 * m) := by rw [← pow_add, two_mul]
        _ ≤ n := h2m_le
    have hmsq_le : m ^ 2 ≤ n := by
      calc m ^ 2 = m * m := sq m
        _ ≤ m * 2 ^ m := Nat.mul_le_mul_left _ hm_le_pow
        _ ≤ n := hm2m_le
    have hm_le_n : m ≤ n := le_trans (Nat.le_mul_of_pos_right m Nat.one_le_two_pow) hm2m_le
    have hnat_bound : (synthClifford S).length ≤ 5 * n + (n / m + 1) * (22 * n) := by
      have hinner : 6 * n + 2 * m + 8 * m * 2 ^ m + 6 * m ^ 2 ≤ 22 * n := by
        have h8 : 8 * m * 2 ^ m = 8 * (m * 2 ^ m) := by ring
        omega
      calc (synthClifford S).length
          ≤ 5 * n + (n / m + 1) * (6 * n + 2 * m + 8 * m * 2 ^ m + 6 * m ^ 2) := hspec
        _ ≤ 5 * n + (n / m + 1) * (22 * n) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left _ hinner) _
    have hdiv_le : ((n / m + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) / m := by
      have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
      have hdivR : ((n / m : ℕ) : ℝ) ≤ (n : ℝ) / m := by
        rw [le_div_iff₀ hmR]
        exact_mod_cast Nat.div_mul_le_self n m
      have h1le : (1 : ℝ) ≤ (n : ℝ) / m := by
        rw [one_le_div hmR]
        exact_mod_cast hm_le_n
      have h2div : 2 * (n : ℝ) / m = (n : ℝ) / m + (n : ℝ) / m := by ring
      push_cast
      linarith
    have hlog_le_4m : Real.log (n : ℝ) ≤ 4 * (m : ℝ) := by
      have hn_lt : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
        exact_mod_cast Nat.lt_pow_succ_log_self (by decide) n
      have hlog_lt : Real.log (n : ℝ) < (Nat.log 2 n + 1 : ℕ) * Real.log 2 := by
        calc Real.log (n : ℝ) < Real.log ((2 : ℝ) ^ (Nat.log 2 n + 1)) :=
              Real.log_lt_log (by positivity) hn_lt
          _ = ((Nat.log 2 n + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 _
      have hnat4 : Nat.log 2 n + 1 ≤ 4 * m := by omega
      have hnat4R : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast hnat4
      have hnonneg : (0 : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hinv_m : (1 : ℝ) / m ≤ 4 / Real.log (n : ℝ) := by
      have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
      rw [div_le_div_iff₀ hmR hlog_pos]
      linarith
    have hlog_le_n : Real.log (n : ℝ) ≤ (n : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n by positivity)
      linarith
    have hn_le_ratio : (n : ℝ) ≤ (n : ℝ) ^ 2 / Real.log (n : ℝ) := by
      rw [le_div_iff₀ hlog_pos, sq]
      exact mul_le_mul_of_nonneg_left hlog_le_n (by positivity)
    have hR : ((synthClifford S).length : ℝ) ≤ 5 * (n : ℝ) + ((n / m + 1 : ℕ) : ℝ) * (22 * n) := by
      exact_mod_cast hnat_bound
    have hterm2 : ((n / m + 1 : ℕ) : ℝ) * (22 * n) ≤ 176 * ((n : ℝ) ^ 2 / Real.log n) := by
      calc ((n / m + 1 : ℕ) : ℝ) * (22 * n)
          ≤ (2 * (n : ℝ) / m) * (22 * n) :=
            mul_le_mul_of_nonneg_right hdiv_le (by positivity)
        _ = 44 * (n : ℝ) ^ 2 * (1 / m) := by ring
        _ ≤ 44 * (n : ℝ) ^ 2 * (4 / Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hinv_m (by positivity)
        _ = 176 * ((n : ℝ) ^ 2 / Real.log n) := by ring
    linarith
  · have hn15 : n ≤ 15 := by omega
    have hlog_le3 : Nat.log 2 n ≤ 3 := by
      have hlt : n < 2 ^ 4 := by omega
      have := (Nat.log_lt_iff_lt_pow (by decide) (by omega : n ≠ 0)).mpr hlt
      omega
    have hm1 : m = 1 := by
      simp only [m, synthesisBlockWidth]
      omega
    have hnat_small : (synthClifford S).length ≤ 1899 := by
      have hbound : 5 * n + (n / m + 1) * (6 * n + 2 * m + 8 * m * 2 ^ m + 6 * m ^ 2) ≤ 1899 := by
        rw [hm1, Nat.div_one]
        have hinner : 6 * n + 2 * 1 + 8 * 1 * 2 ^ 1 + 6 * 1 ^ 2 = 6 * n + 24 := by ring
        rw [hinner]
        have hprod : (n + 1) * (6 * n + 24) ≤ 16 * 114 :=
          Nat.mul_le_mul (by omega) (by omega)
        omega
      exact hspec.trans hbound
    have hlog_le4 : Real.log (n : ℝ) ≤ 4 := by
      have hn_lt : (n : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ) := by
        have : n ≤ 16 := by omega
        exact_mod_cast this
      calc Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ (4 : ℕ)) :=
            Real.log_le_log (by positivity) hn_lt
        _ = 4 * Real.log 2 := by rw [Real.log_pow]; norm_num
        _ ≤ 4 := by linarith
    have hratio_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 / Real.log (n : ℝ) := by
      rw [one_le_div hlog_pos]
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    have hR : ((synthClifford S).length : ℝ) ≤ 1899 := by exact_mod_cast hnat_small
    linarith

end Papers.arxiv_2505_08069
