module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tea Štrekelj, "Quantum Max Cut for complete
   tripartite graphs", arXiv:2512.03740 (v1), https://arxiv.org/abs/2512.03740. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_03740.Defs
public import TauCeti.RepresentationTheory.Symmetric.Specht.Complex

import PaperLib.RepresentationTheory.SymmetricGroup.Immanant
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Combinatorics.Young.Diagram
import TauCeti.Combinatorics.Young.Partitions
import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Decomposition
import TauCeti.RepresentationTheory.Rep.DirectSum.Character
import TauCeti.RepresentationTheory.Simple.Basic

/-!
# Swap-Algebra Decomposition, Complete-Graph Eigenvalues, and Tripartite Branching

Formalization of the $d$-swap algebra decomposition (`swapAlgebraEquiv`), complete-graph block
eigenvalue identity (`cliqueEigenvalue_eq_row_sum`), tripartite Hamiltonian decomposition and 3-fold
Littlewood–Richardson branching (`nonempty_iso_res_tripartitePermHom_spechtModuleℂ`), tripartite
spectral reduction (`hasEigenvalue_qmcHamiltonian_completeTripartiteGraph_iff`), and the $d = 1$
solution (`qmcMaxEigenvalue_one_completeTripartiteGraph`) for *Quantum Max Cut for complete
tripartite graphs* (`arXiv:2512.03740v1`).

## Main declarations

- `Papers.arxiv_2512_03740.asAlgebraHom_spechtModuleℂ_surjective`,
  `Papers.arxiv_2512_03740.range_asAlgebraHom_spechtModuleℂ_eq_top`,
  `Papers.arxiv_2512_03740.permTensorActionAlgHom_eq_zero_iff`,
  `Papers.arxiv_2512_03740.swapAlgebraEquiv`,
  `Papers.arxiv_2512_03740.hasEigenvalue_permTensorActionAlgHom_iff`
- `Papers.arxiv_2512_03740.asAlgebraHom_spechtModuleℂ_qmcGroupElem_top`,
  `Papers.arxiv_2512_03740.six_mul_cliqueEigenvalue_eq`,
  `Papers.arxiv_2512_03740.cliqueEigenvalue_eq_row_sum`
- `Papers.arxiv_2512_03740.tripartitePermHom`,
  `Papers.arxiv_2512_03740.qmcGroupElem_completeTripartiteGraph`,
  `Papers.arxiv_2512_03740.asAlgebraHom_spechtModuleℂ_qmcGroupElem_completeTripartiteGraph`,
  `Papers.arxiv_2512_03740.nonempty_iso_res_tripartitePermHom_spechtModuleℂ`,
  `Papers.arxiv_2512_03740.hasEigenvalue_spechtModuleℂ_qmcGroupElem_completeTripartiteGraph_iff`,
  `Papers.arxiv_2512_03740.hasEigenvalue_qmcHamiltonian_completeTripartiteGraph_iff`,
  `Papers.arxiv_2512_03740.isGreatest_qmcHamiltonian_completeTripartiteGraph_of_xiValue`,
  `Papers.arxiv_2512_03740.qmcMaxEigenvalue_completeTripartiteGraph_eq`
- `Papers.arxiv_2512_03740.isValidLRTuple_indiscrete`,
  `Papers.arxiv_2512_03740.qmcMaxEigenvalue_one_completeTripartiteGraph`

## Source correspondence

Source file: `swaps2.tex` (`arXiv:2512.03740v1`)

- Theorem 1.4 (`[KSV+, Theorem 2.2]`, `swaps2.tex:327-332`):
  `asAlgebraHom_spechtModuleℂ_surjective`, `range_asAlgebraHom_spechtModuleℂ_eq_top`,
  `permTensorActionAlgHom_eq_zero_iff`, `swapAlgebraEquiv`,
  `hasEigenvalue_permTensorActionAlgHom_iff`.
- Proposition 2.1 (`\label{eq:etaD}`, `swaps2.tex:430-439`):
  `asAlgebraHom_spechtModuleℂ_qmcGroupElem_top`, `six_mul_cliqueEigenvalue_eq`,
  `cliqueEigenvalue_eq_row_sum`.
- `\label{eq:ham}` & `\label{e:LR}` (`swaps2.tex:420-452`): `tripartitePermHom`,
  `qmcGroupElem_completeTripartiteGraph`,
  `asAlgebraHom_spechtModuleℂ_qmcGroupElem_completeTripartiteGraph`,
  `nonempty_iso_res_tripartitePermHom_spechtModuleℂ`.
- Proposition 2.2 (`\label{eq:lmn}`, `swaps2.tex:462-468`):
  `hasEigenvalue_spechtModuleℂ_qmcGroupElem_completeTripartiteGraph_iff`,
  `hasEigenvalue_qmcHamiltonian_completeTripartiteGraph_iff`,
  `isGreatest_qmcHamiltonian_completeTripartiteGraph_of_xiValue`,
  `qmcMaxEigenvalue_completeTripartiteGraph_eq`.
- Remark 2.7 (`swaps2.tex:553-555`): `isValidLRTuple_indiscrete`,
  `qmcMaxEigenvalue_one_completeTripartiteGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_03740

open CategoryTheory
open scoped BigOperators DirectSum TensorProduct

/-! ### Section 1: Theorem 1.4 — Decomposition of the $d$-swap algebra -/

private noncomputable abbrev spechtRepℂ {n : ℕ} (lam : n.Partition) :
    Representation ℂ (Equiv.Perm (Fin n)) (TauCeti.spechtModuleℂ lam).V :=
  (TauCeti.spechtModuleℂ lam).ρ

/-- Burnside's density theorem on every complex Specht module $V_\lambda$. -/
theorem asAlgebraHom_spechtModuleℂ_surjective {n : ℕ} (lam : n.Partition) :
    Function.Surjective (Representation.asAlgebraHom (TauCeti.spechtModuleℂ lam).ρ) :=
  Representation.asAlgebraHom_surjective_of_isIrreducible (spechtRepℂ lam)
    (FDRep.isIrreducible_of_simple (TauCeti.spechtModuleℂ lam))

/-- For every $\lambda \vdash n$, $\rho_\lambda(\mathbb{C}[S_n]) = \top$. -/
theorem range_asAlgebraHom_spechtModuleℂ_eq_top {n : ℕ} (lam : n.Partition) :
    (Representation.asAlgebraHom (TauCeti.spechtModuleℂ lam).ρ).range = ⊤ :=
  eq_top_iff.mpr fun T _ ↦ (AlgHom.mem_range _).mpr (asAlgebraHom_spechtModuleℂ_surjective lam T)

private theorem asAlgebraHom_spechtModuleℂ_spechtCentralIdempotent {n : ℕ} (mu nu : n.Partition) :
    (spechtRepℂ nu).asAlgebraHom (TauCeti.spechtCentralIdempotent ℂ mu) =
      if mu = nu then LinearMap.id else 0 := by
  let ρℚ : Representation ℚ (Equiv.Perm (Fin n)) (TauCeti.spechtModule (R := ℚ) nu).V :=
    (TauCeti.spechtModule (R := ℚ) nu).ρ
  have hmap (x : MonoidAlgebra ℚ (Equiv.Perm (Fin n))) :
      (Representation.baseChange ℂ ρℚ).asAlgebraHom
        (MonoidAlgebra.mapAlgHom (Equiv.Perm (Fin n)) (Algebra.ofId ℚ ℂ) x) =
      (ρℚ.asAlgebraHom x).baseChange ℂ := MonoidAlgebra.induction_linear x (by simp)
      (fun _ _ ha hb ↦ by rw [map_add, map_add, ha, hb, ← LinearMap.baseChange_add, ← map_add])
      (fun _ _ ↦ by rw [MonoidAlgebra.mapAlgHom_single, Representation.asAlgebraHom_single,
        Representation.asAlgebraHom_single, Algebra.ofId_apply, Representation.baseChange_apply,
        LinearMap.baseChange_smul, IsScalarTower.algebraMap_smul])
  suffices ∀ X : FDRep ℂ (Equiv.Perm (Fin n)), X = FDRep.of (Representation.baseChange ℂ ρℚ) →
      Representation.asAlgebraHom X.ρ (TauCeti.spechtCentralIdempotent ℂ mu) =
        if mu = nu then LinearMap.id else 0 from
    this (TauCeti.spechtModuleℂ nu) (TauCeti.spechtModuleℂ_def nu)
  rintro _ rfl
  change (Representation.baseChange ℂ ρℚ).asAlgebraHom (TauCeti.spechtCentralIdempotent ℂ mu) = _
  rw [← TauCeti.map_spechtCentralIdempotent (Algebra.ofId ℚ ℂ) mu, hmap,
    TauCeti.asAlgebraHom_spechtCentralIdempotent_spechtModule]
  split_ifs; · exact LinearMap.baseChange_id
  · exact LinearMap.baseChange_zero
private theorem asAlgebraHom_directSum_apply {ι G : Type*} [Group G] {W : ι → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)] (σ : ∀ i, Representation ℂ G (W i))
    (x : MonoidAlgebra ℂ G) (u : ⨁ i, W i) (i : ι) :
    (Representation.directSum σ).asAlgebraHom x u i = (σ i).asAlgebraHom x (u i) :=
  MonoidAlgebra.induction_linear x (by simp) (fun _ _ ha hb ↦ by simp [map_add, ha, hb])
    (fun _ _ ↦ by simp [Representation.asAlgebraHom_single, DirectSum.smul_apply])
private theorem toLinearEquiv_asAlgebraHom {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (e : ρ.Equiv σ) (a : MonoidAlgebra ℂ G) (v : V) :
    e.toLinearEquiv (ρ.asAlgebraHom a v) = σ.asAlgebraHom a (e.toLinearEquiv v) :=
  e.toIntertwiningMap.apply_asAlgebraHom a v
private theorem hasEigenvalue_of_equiv_directSum {ι G V : Type*} [Group G] [AddCommGroup V]
    [Module ℂ V] {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    {ρ : Representation ℂ G V} {σ : ∀ i, Representation ℂ G (W i)}
    (e : ρ.Equiv (Representation.directSum σ)) (a : MonoidAlgebra ℂ G) (z : ℂ) :
    (ρ.asAlgebraHom a).HasEigenvalue z ↔ ∃ i : ι, ((σ i).asAlgebraHom a).HasEigenvalue z := by
  classical
  let f := e.toLinearEquiv
  simp only [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff, Module.End.mem_eigenspace_iff]
  refine ⟨fun ⟨v, hv, hv_ne⟩ ↦ ?_, fun ⟨i, w, hw, hw_ne⟩ ↦ ?_⟩
  · have hfv : f v ≠ 0 := fun h0 ↦ hv_ne (f.injective (h0.trans (map_zero f).symm))
    obtain ⟨i, hi⟩ : ∃ i, f v i ≠ 0 := by by_contra! h; exact hfv (DFinsupp.ext h)
    have h1 := congrArg (fun u ↦ u i) (toLinearEquiv_asAlgebraHom e a v)
    rw [hv, map_smul, DirectSum.smul_apply, asAlgebraHom_directSum_apply, eq_comm] at h1
    exact ⟨i, f v i, h1, hi⟩
  · let u := DirectSum.lof ℂ ι W i w
    have hu_ne : f.symm u ≠ 0 := fun h0 ↦ hw_ne <| by
      have hi0 := congrArg (fun x ↦ x i) ((f.apply_symm_apply u).symm.trans (by rw [h0, map_zero]))
      dsimp only [u] at hi0
      rwa [DirectSum.zero_apply, DirectSum.lof_eq_of, DirectSum.of_apply, dite_eq_left rfl] at hi0
    refine ⟨f.symm u, f.injective ?_, hu_ne⟩
    rw [toLinearEquiv_asAlgebraHom, f.apply_symm_apply, map_smul, f.apply_symm_apply]
    ext j; rw [DirectSum.smul_apply, asAlgebraHom_directSum_apply]
    rcases eq_or_ne j i with rfl | hji
    · dsimp only [u]; rw [DirectSum.lof_eq_of, DirectSum.of_apply, dite_eq_left rfl]; exact hw
    · dsimp only [u]
      rw [DirectSum.lof_eq_of, DirectSum.of_apply, dite_eq_right hji.symm, map_zero, smul_zero]
private theorem exists_permTensorAction_directSum_equiv (d n : ℕ) :
    ∃ m : {lam : n.Partition // partitionHeight lam ≤ d} → ℕ, (∀ lam, 0 < m lam) ∧
      Nonempty ((TauCeti.permTensorAction ℂ d n).Equiv (Representation.directSum
        fun i : Σ lam : {lam : n.Partition // partitionHeight lam ≤ d}, Fin (m lam) ↦
          spechtRepℂ i.1.1)) := by
  let _ : FiniteDimensional ℂ (QuditSpace d n) :=
    Module.Finite.of_basis (TauCeti.tensorPowerBasis ℂ d n)
  let ρ := TauCeti.permTensorAction ℂ d n
  let mult (lam : n.Partition) :=
    Module.finrank ℂ (LinearMap.range (ρ.asAlgebraHom (lam.youngSymmetrizer ℂ)))
  have hmult_ne (lam : n.Partition) : mult lam ≠ 0 ↔ partitionHeight lam ≤ d := by
    let reind := PiTensorProduct.reindex ℂ (fun _ ↦ Fin d → ℂ)
      (finCongr (YoungDiagram.card_ofPartition lam))
    rw [show mult lam ≠ 0 ↔ LinearMap.range (ρ.asAlgebraHom (lam.youngSymmetrizer ℂ)) ≠ ⊥ from
        Submodule.finrank_eq_zero.not, ← TauCeti.map_reindex_weylModuleOfShape ℂ d n lam,
      partitionHeight_def, ← not_lt, ← TauCeti.weylModuleOfShape_eq_bot_iff (k := ℂ) d,
      ← Subrepresentation.toSubmodule_injective.eq_iff, Subrepresentation.toSubmodule_bot]
    refine not_congr ⟨fun h ↦ (Submodule.eq_bot_iff _).mpr fun x hx ↦ reind.injective ?_,
      fun h ↦ by rw [h, Submodule.map_bot]⟩
    simpa using (h ▸ ⟨x, hx, rfl⟩ : reind x ∈ (⊥ : Submodule ℂ (QuditSpace d n)))
  refine ⟨fun lam ↦ mult lam.1, fun lam ↦ Nat.pos_of_ne_zero ((hmult_ne lam.1).mpr lam.2), ?_⟩
  apply Representation.nonempty_equiv_of_character_eq
  have hrepr (lam : n.Partition) :
      (TauCeti.spechtCharacterBasis n).repr (TauCeti.ClassFunction.ofCharacter ρ) lam =
        (mult lam : ℂ) := by
    rw [TauCeti.spechtCharacterBasis_repr, TauCeti.ClassFunction.characterPairing_ofCharacter,
      Nat.card_perm, Nat.card_fin]
    have hsum : ∑ g : Equiv.Perm (Fin n), (spechtRepℂ lam).character g * ρ.character g⁻¹ =
        (n.factorial : ℂ) * (mult lam : ℂ) := by
      dsimp only [mult]; rw [ρ.factorial_mul_finrank_range_asAlgebraHom_youngSymmetrizer lam]
      refine Fintype.sum_equiv (Equiv.inv _) _ _ fun g ↦ ?_; simp only [Equiv.inv_apply]
      rw [show (spechtRepℂ lam).character g = (TauCeti.spechtModuleℂ lam).character g from rfl,
        TauCeti.character_spechtModuleℂ_intCast, TauCeti.spechtChar_inv]
    rw [hsum, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)]
  have hcf := (TauCeti.spechtCharacterBasis n).sum_repr (TauCeti.ClassFunction.ofCharacter ρ)
  funext g
  have hg := congrArg (fun f : TauCeti.ClassFunction ℂ (Equiv.Perm (Fin n)) ↦ f.1 g) hcf.symm
  simp only [TauCeti.ClassFunction.ofCharacter_apply, hrepr, TauCeti.spechtCharacterBasis_apply,
    Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] at hg
  rw [hg, Representation.char_directSum, Fintype.sum_sigma]
  simp only [spechtRepℂ, FDRep.character_ρ, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun x ↦ partitionHeight x ≤ d))
    (fun x _ hx ↦ by
      rw [not_ne_iff.mp (mt (hmult_ne x).mp (by simpa using hx)), Nat.cast_zero, zero_mul])]
  exact (Finset.sum_bij (fun lam _ ↦ lam.1)
    (fun lam _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, lam.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)).symm

/-- An element $a \in \mathbb{C}[S_n]$ acts as $0$ on $(\mathbb{C}^d)^{\otimes n}$ iff it acts as
$0$ on $V_\lambda$ for every $\lambda \vdash n$ of height at most $d$. -/
theorem permTensorActionAlgHom_eq_zero_iff (d n : ℕ) (a : MonoidAlgebra ℂ (Equiv.Perm (Fin n))) :
    TauCeti.permTensorActionAlgHom ℂ d n a = 0 ↔ ∀ lam : n.Partition, partitionHeight lam ≤ d →
      Representation.asAlgebraHom (TauCeti.spechtModuleℂ lam).ρ a = 0 := by
  classical
  obtain ⟨m, hm_pos, ⟨e⟩⟩ := exists_permTensorAction_directSum_equiv d n
  let f := e.toLinearEquiv; rw [TauCeti.permTensorActionAlgHom_def]
  refine ⟨fun ha lam hlam ↦ LinearMap.ext fun w ↦ ?_,
    fun hall ↦ LinearMap.ext fun v ↦ f.injective ?_⟩
  · let ι := Σ μ : {μ : n.Partition // partitionHeight μ ≤ d}, Fin (m μ)
    let i : ι := ⟨⟨lam, hlam⟩, ⟨0, hm_pos ⟨lam, hlam⟩⟩⟩
    let u := DirectSum.lof ℂ ι (fun j ↦ (TauCeti.spechtModuleℂ j.1.1).V) i w
    have h1 := congrArg (fun x ↦ x i) (toLinearEquiv_asAlgebraHom e a (f.symm u))
    dsimp only [u] at h1
    rw [ha, LinearMap.zero_apply, map_zero, DirectSum.zero_apply, f.apply_symm_apply,
      asAlgebraHom_directSum_apply, DirectSum.lof_eq_of, DirectSum.of_apply, dite_eq_left rfl] at h1
    exact h1.symm
  · rw [LinearMap.zero_apply, map_zero, toLinearEquiv_asAlgebraHom]
    ext i; rw [DirectSum.zero_apply, asAlgebraHom_directSum_apply]
    change Representation.asAlgebraHom (TauCeti.spechtModuleℂ i.1.1).ρ a (f v i) = 0
    rw [hall i.1.1 i.1.2, LinearMap.zero_apply]

private noncomputable def truncatedSpechtAlgHom (d n : ℕ) :
    MonoidAlgebra ℂ (Equiv.Perm (Fin n)) →ₐ[ℂ]
      ∀ lam : {lam : n.Partition // partitionHeight lam ≤ d},
        (Representation.asAlgebraHom (TauCeti.spechtModuleℂ lam.1).ρ).range :=
  AlgHom.pi fun lam ↦ (Representation.asAlgebraHom (TauCeti.spechtModuleℂ lam.1).ρ).rangeRestrict
private theorem truncatedSpechtAlgHom_surjective (d n : ℕ) :
    Function.Surjective (truncatedSpechtAlgHom d n) := fun f ↦ by
  choose g hg using fun lam : {lam : n.Partition // partitionHeight lam ≤ d} ↦
    (AlgHom.mem_range _).mp (f lam).2
  refine ⟨∑ lam : {lam : n.Partition // partitionHeight lam ≤ d},
    TauCeti.spechtCentralIdempotent ℂ lam.1 * g lam, funext fun nu ↦ Subtype.ext ?_⟩
  change (spechtRepℂ nu.1).asAlgebraHom _ = (f nu).1; rw [map_sum, Finset.sum_eq_single nu]
  · rw [map_mul, asAlgebraHom_spechtModuleℂ_spechtCentralIdempotent, ite_eq_left rfl,
      ← Module.End.one_eq_id, one_mul, hg nu]
  · intro lam _ hne; rw [map_mul, asAlgebraHom_spechtModuleℂ_spechtCentralIdempotent,
      ite_eq_right (fun h ↦ hne (Subtype.ext h)), zero_mul]
  · exact fun h ↦ False.elim (h (Finset.mem_univ nu))
private noncomputable def rangePreimage {A C : Type*} [Semiring A] [Semiring C]
    [Algebra ℂ A] [Algebra ℂ C] (f : A →ₐ[ℂ] C) (u : f.range) : A :=
  ((AlgHom.mem_range f).mp u.2).choose
private theorem rangePreimage_spec {A C : Type*} [Semiring A] [Semiring C]
    [Algebra ℂ A] [Algebra ℂ C] (f : A →ₐ[ℂ] C) (u : f.range) : f (rangePreimage f u) = u.1 :=
  ((AlgHom.mem_range f).mp u.2).choose_spec
private noncomputable def algEquivRangeOfSurjective {A B C : Type*} [Semiring A] [Semiring B]
    [Semiring C] [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ C] (f : A →ₐ[ℂ] C) (g : A →ₐ[ℂ] B)
    (hsurj : Function.Surjective g) (hker : ∀ x y : A, f x = f y ↔ g x = g y) : f.range ≃ₐ[ℂ] B :=
  have heq (u : f.range) (a : A) (ha : f a = u.1) : g (rangePreimage f u) = g a :=
    (hker _ _).mp ((rangePreimage_spec f u).trans ha.symm)
  { toFun u := g (rangePreimage f u)
    invFun b := ⟨f (hsurj b).choose, (AlgHom.mem_range f).mpr ⟨(hsurj b).choose, rfl⟩⟩
    left_inv u := Subtype.ext <|
      ((hker _ _).mpr (hsurj (g (rangePreimage f u))).choose_spec).trans (rangePreimage_spec f u)
    right_inv b := (heq _ _ rfl).trans (hsurj b).choose_spec
    map_mul' u v := (heq _ _ (by rw [map_mul, rangePreimage_spec, rangePreimage_spec]; rfl)).trans
      (map_mul g _ _)
    map_add' u v := (heq _ _ (by rw [map_add, rangePreimage_spec, rangePreimage_spec]; rfl)).trans
      (map_add g _ _)
    commutes' c := (heq _ _ (by rw [AlgHom.commutes]; rfl)).trans (AlgHom.commutes g c) }

/-- Canonical $\mathbb{C}$-algebra isomorphism decomposing the $d$-swap algebra
$M_n^{\mathrm{Sw}_d}(\mathbb{C})$ into
$\prod_{\mathrm{ht}(\lambda) \le d} \rho_\lambda(\mathbb{C}[S_n])$. -/
noncomputable def swapAlgebraEquiv (d n : ℕ) :
    swapAlgebra d n ≃ₐ[ℂ] ∀ lam : {lam : n.Partition // partitionHeight lam ≤ d},
      (Representation.asAlgebraHom (TauCeti.spechtModuleℂ lam.1).ρ).range :=
  (Subalgebra.equivOfEq _ _ (swapAlgebra_def d n)).trans <|
    algEquivRangeOfSurjective (TauCeti.permTensorActionAlgHom ℂ d n) (truncatedSpechtAlgHom d n)
      (truncatedSpechtAlgHom_surjective d n) fun x y ↦ by
        rw [← sub_eq_zero (a := TauCeti.permTensorActionAlgHom ℂ d n x), ← map_sub,
          permTensorActionAlgHom_eq_zero_iff]
        refine ⟨fun h ↦ funext fun lam ↦ Subtype.ext ?_, fun h lam hlam ↦ ?_⟩
        · change Representation.asAlgebraHom (TauCeti.spechtModuleℂ lam.1).ρ x =
            Representation.asAlgebraHom (TauCeti.spechtModuleℂ lam.1).ρ y
          exact sub_eq_zero.mp (by rw [← map_sub]; exact h lam.1 lam.2)
        · rw [map_sub, sub_eq_zero]; exact congrArg (fun f ↦ (f ⟨lam, hlam⟩).1) h

@[simp]
theorem swapAlgebraEquiv_apply_permTensorActionAlgHom (d n : ℕ)
    (a : MonoidAlgebra ℂ (Equiv.Perm (Fin n)))
    (ha : TauCeti.permTensorActionAlgHom ℂ d n a ∈ swapAlgebra d n :=
      mem_swapAlgebra_iff.mpr ⟨a, rfl⟩) (lam : {lam : n.Partition // partitionHeight lam ≤ d}) :
    (swapAlgebraEquiv d n ⟨TauCeti.permTensorActionAlgHom ℂ d n a, ha⟩ lam :
        Module.End ℂ (TauCeti.spechtModuleℂ lam.1).V) =
      Representation.asAlgebraHom (TauCeti.spechtModuleℂ lam.1).ρ a := by
  let u := Subalgebra.equivOfEq _ _ (swapAlgebra_def d n)
    ⟨TauCeti.permTensorActionAlgHom ℂ d n a, ha⟩
  have hu : TauCeti.permTensorActionAlgHom ℂ d n
      (rangePreimage (TauCeti.permTensorActionAlgHom ℂ d n) u - a) = 0 := by
    rw [map_sub, rangePreimage_spec]; exact sub_self _
  change Representation.asAlgebraHom (TauCeti.spechtModuleℂ lam.1).ρ
      (rangePreimage (TauCeti.permTensorActionAlgHom ℂ d n) u) =
    Representation.asAlgebraHom (TauCeti.spechtModuleℂ lam.1).ρ a
  refine sub_eq_zero.mp ?_; rw [← map_sub]
  exact (permTensorActionAlgHom_eq_zero_iff d n _).mp hu lam.1 lam.2

/-- Spectral block reduction on $(\mathbb{C}^d)^{\otimes n}$ across $\mathrm{ht}(\lambda) \le d$. -/
theorem hasEigenvalue_permTensorActionAlgHom_iff (d n : ℕ)
    (a : MonoidAlgebra ℂ (Equiv.Perm (Fin n))) (z : ℂ) :
    (TauCeti.permTensorActionAlgHom ℂ d n a).HasEigenvalue z ↔
      ∃ lam : n.Partition, partitionHeight lam ≤ d ∧
        (Representation.asAlgebraHom (TauCeti.spechtModuleℂ lam).ρ a).HasEigenvalue z := by
  obtain ⟨m, hm_pos, ⟨e⟩⟩ := exists_permTensorAction_directSum_equiv d n
  rw [TauCeti.permTensorActionAlgHom_def, hasEigenvalue_of_equiv_directSum e a z]
  exact ⟨fun ⟨i, hz⟩ ↦ ⟨i.1.1, i.1.2, hz⟩,
    fun ⟨lam, hht, hz⟩ ↦ ⟨⟨⟨lam, hht⟩, ⟨0, hm_pos ⟨lam, hht⟩⟩⟩, hz⟩⟩

/-! ### Section 2: Complete-graph block scalar and Proposition 2.1 -/

/-- On every complex Specht module $V_\lambda$, `qmcGroupElem ⊤` acts as scalar multiplication
by $\eta_\lambda$. -/
theorem asAlgebraHom_spechtModuleℂ_qmcGroupElem_top {n : ℕ} (lam : n.Partition) :
    Representation.asAlgebraHom (TauCeti.spechtModuleℂ lam).ρ
        (qmcGroupElem (⊤ : SimpleGraph (Fin n))) = (cliqueEigenvalue lam : ℂ) • LinearMap.id := by
  rw [qmcGroupElem_top, map_sub, map_smul, map_one, map_smul,
    TauCeti.asAlgebraHom_spechtModuleℂ_transpositionSum, Module.End.one_eq_id, smul_smul,
    ← sub_smul]; congr 1; rw [cliqueEigenvalue_def]
  have hnat : 2 * n.choose 2 = n * (n - 1) :=
    Nat.choose_two_right n ▸ Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  rcases n with _ | k; · simp
  have hk : (2 : ℂ) * ((k + 1).choose 2 : ℂ) = (((k + 1) * k : ℕ) : ℂ) := by exact_mod_cast hnat
  rw [hk]; push_cast; ring

private theorem six_mul_sum_range_sq (d : ℕ) :
    6 * ∑ k ∈ Finset.range d, (k : ℤ) ^ 2 = (d : ℤ) * ((d : ℤ) - 1) * (2 * (d : ℤ) - 1) := by
  induction d with
  | zero => simp
  | succ d ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

/-- Integer row-length formula for $6 \eta_\lambda$ when $\mathrm{ht}(\lambda) \le d$. -/
theorem six_mul_cliqueEigenvalue_eq {d n : ℕ} (lam : n.Partition) (hlam : partitionHeight lam ≤ d) :
    6 * cliqueEigenvalue lam = 6 * (n : ℤ) ^ 2 + (d : ℤ) * ((d : ℤ) - 1) * (2 * (d : ℤ) - 1) -
      6 * ∑ k ∈ Finset.range d, (((YoungDiagram.ofPartition lam).rowLen k : ℤ) - (k : ℤ)) ^ 2 := by
  set D := YoungDiagram.ofPartition lam
  have hcol : D.colLen 0 ≤ d := partitionHeight_def lam ▸ hlam
  have hcard : (∑ k ∈ Finset.range d, (D.rowLen k : ℤ)) = (n : ℤ) := by
    have h := D.card_eq_sum_range_rowLen hcol
    rw [YoungDiagram.card_ofPartition] at h; exact_mod_cast h.symm
  have hcont : 2 * lam.totalContent =
      ∑ k ∈ Finset.range d, (D.rowLen k : ℤ) * ((D.rowLen k : ℤ) - 1 - 2 * (k : ℤ)) :=
    Nat.Partition.totalContent_def lam ▸ D.two_mul_contentSum_eq_sum_range hcol
  have hsq : ∑ k ∈ Finset.range d, ((D.rowLen k : ℤ) - (k : ℤ)) ^ 2 =
      2 * lam.totalContent + (n : ℤ) + ∑ k ∈ Finset.range d, (k : ℤ) ^ 2 := by
    have hterm (k : ℕ) : ((D.rowLen k : ℤ) - (k : ℤ)) ^ 2 =
        (D.rowLen k : ℤ) * ((D.rowLen k : ℤ) - 1 - 2 * (k : ℤ)) +
          (D.rowLen k : ℤ) + (k : ℤ) ^ 2 := by ring
    simp_rw [hterm, Finset.sum_add_distrib]; rw [hcont, hcard]
  rw [cliqueEigenvalue_def, hsq, mul_add, mul_add, six_mul_sum_range_sq]; ring

/-- Row-length formula for $\eta_\lambda$ over $\mathbb{R}$ when $\mathrm{ht}(\lambda) \le d$. -/
theorem cliqueEigenvalue_eq_row_sum {d n : ℕ} (lam : n.Partition) (hlam : partitionHeight lam ≤ d) :
    (cliqueEigenvalue lam : ℝ) = (n : ℝ) ^ 2 + (d : ℝ) * ((d : ℝ) - 1) * (2 * (d : ℝ) - 1) / 6 -
      ∑ k ∈ Finset.range d, (((YoungDiagram.ofPartition lam).rowLen k : ℝ) - (k : ℝ)) ^ 2 := by
  have h := congrArg (Int.cast : ℤ → ℝ) (six_mul_cliqueEigenvalue_eq lam hlam)
  push_cast at h; linarith

/-! ### Section 3: Tripartite decomposition and Proposition 2.2 -/

/-- Canonical block embedding $S_p \times S_q \times S_r \hookrightarrow S_{p+q+r}$. -/
def tripartitePermHom (p q r : ℕ) :
    Equiv.Perm (Fin p) × Equiv.Perm (Fin q) × Equiv.Perm (Fin r) →* Equiv.Perm (Fin (p + q + r)) :=
  (Equiv.Perm.finSumPermHom (p + q) r).comp <|
    (MonoidHom.prodMap (Equiv.Perm.finSumPermHom p q) (MonoidHom.id _)).comp
      MulEquiv.prodAssoc.symm.toMonoidHom

theorem tripartitePermHom_def (p q r : ℕ) :
    tripartitePermHom p q r = (Equiv.Perm.finSumPermHom (p + q) r).comp
      ((MonoidHom.prodMap (Equiv.Perm.finSumPermHom p q) (MonoidHom.id _)).comp
        MulEquiv.prodAssoc.symm.toMonoidHom) := (rfl)

@[simp]
theorem tripartitePermHom_apply (p q r : ℕ)
    (σ₁ : Equiv.Perm (Fin p)) (σ₂ : Equiv.Perm (Fin q)) (σ₃ : Equiv.Perm (Fin r)) :
    tripartitePermHom p q r (σ₁, σ₂, σ₃) =
      Equiv.Perm.finSumPerm (Equiv.Perm.finSumPerm σ₁ σ₂) σ₃ := by simp [tripartitePermHom_def]

theorem tripartitePermHom_injective (p q r : ℕ) :
    Function.Injective (tripartitePermHom p q r) := by
  rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
  rw [tripartitePermHom_apply, tripartitePermHom_apply,
    ← Equiv.Perm.finSumPermHom_apply (Equiv.Perm.finSumPerm a₁ b₁, c₁),
    ← Equiv.Perm.finSumPermHom_apply (Equiv.Perm.finSumPerm a₂ b₂, c₂)] at h
  have h1 := Equiv.Perm.finSumPermHom_injective_outer_induction (p + q) r h
  have h12 : Equiv.Perm.finSumPermHom p q (a₁, b₁) = Equiv.Perm.finSumPermHom p q (a₂, b₂) := by
    rw [Equiv.Perm.finSumPermHom_apply, Equiv.Perm.finSumPermHom_apply]; exact (Prod.mk.inj h1).1
  have h2 := Equiv.Perm.finSumPermHom_injective_outer_induction p q h12
  exact Prod.ext (Prod.mk.inj h2).1 (Prod.ext (Prod.mk.inj h2).2 (Prod.mk.inj h1).2)

/-- First-block subgroup inclusion $S_p \hookrightarrow S_{p+q+r}$. -/
def inlPermHom (p q r : ℕ) : Equiv.Perm (Fin p) →* Equiv.Perm (Fin (p + q + r)) :=
  (tripartitePermHom p q r).comp (MonoidHom.inl _ _)

theorem inlPermHom_def (p q r : ℕ) :
    inlPermHom p q r = (tripartitePermHom p q r).comp (MonoidHom.inl _ _) := (rfl)

/-- Second-block subgroup inclusion $S_q \hookrightarrow S_{p+q+r}$. -/
def midPermHom (p q r : ℕ) : Equiv.Perm (Fin q) →* Equiv.Perm (Fin (p + q + r)) :=
  (tripartitePermHom p q r).comp ((MonoidHom.inr _ _).comp (MonoidHom.inl _ _))

theorem midPermHom_def (p q r : ℕ) : midPermHom p q r =
    (tripartitePermHom p q r).comp ((MonoidHom.inr _ _).comp (MonoidHom.inl _ _)) := (rfl)

/-- Third-block subgroup inclusion $S_r \hookrightarrow S_{p+q+r}$. -/
def inrPermHom (p q r : ℕ) : Equiv.Perm (Fin r) →* Equiv.Perm (Fin (p + q + r)) :=
  (tripartitePermHom p q r).comp ((MonoidHom.inr _ _).comp (MonoidHom.inr _ _))

theorem inrPermHom_def (p q r : ℕ) : inrPermHom p q r =
    (tripartitePermHom p q r).comp ((MonoidHom.inr _ _).comp (MonoidHom.inr _ _)) := (rfl)

theorem commute_inlPermHom_midPermHom (p q r : ℕ) (σ₁ : Equiv.Perm (Fin p))
    (σ₂ : Equiv.Perm (Fin q)) : Commute (inlPermHom p q r σ₁) (midPermHom p q r σ₂) := by
  change tripartitePermHom p q r (σ₁, 1, 1) * tripartitePermHom p q r (1, σ₂, 1) =
    tripartitePermHom p q r (1, σ₂, 1) * tripartitePermHom p q r (σ₁, 1, 1)
  rw [← map_mul, ← map_mul]; simp
theorem commute_inlPermHom_inrPermHom (p q r : ℕ) (σ₁ : Equiv.Perm (Fin p))
    (σ₃ : Equiv.Perm (Fin r)) : Commute (inlPermHom p q r σ₁) (inrPermHom p q r σ₃) := by
  change tripartitePermHom p q r (σ₁, 1, 1) * tripartitePermHom p q r (1, 1, σ₃) =
    tripartitePermHom p q r (1, 1, σ₃) * tripartitePermHom p q r (σ₁, 1, 1)
  rw [← map_mul, ← map_mul]; simp
theorem commute_midPermHom_inrPermHom (p q r : ℕ) (σ₂ : Equiv.Perm (Fin q))
    (σ₃ : Equiv.Perm (Fin r)) : Commute (midPermHom p q r σ₂) (inrPermHom p q r σ₃) := by
  change tripartitePermHom p q r (1, σ₂, 1) * tripartitePermHom p q r (1, 1, σ₃) =
    tripartitePermHom p q r (1, 1, σ₃) * tripartitePermHom p q r (1, σ₂, 1)
  rw [← map_mul, ← map_mul]; simp
private theorem finSumPerm_swap_one {a b : ℕ} (i j : Fin a) :
    Equiv.Perm.finSumPerm (Equiv.swap i j) (1 : Equiv.Perm (Fin b)) =
      Equiv.swap (Fin.castAdd b i) (Fin.castAdd b j) := by
  ext x; rcases finSumFinEquiv.surjective x with ⟨u | v, rfl⟩
  · rw [finSumFinEquiv_apply_left, Equiv.Perm.finSumPerm_apply_castAdd,
      (Fin.castAdd_injective a b).swap_apply]
  · rw [finSumFinEquiv_apply_right, Equiv.Perm.finSumPerm_apply_natAdd, Equiv.Perm.one_apply,
      Equiv.swap_apply_of_ne_of_ne] <;>
      exact Fin.ne_of_gt (by simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega)
private theorem finSumPerm_one_swap {a b : ℕ} (i j : Fin b) :
    Equiv.Perm.finSumPerm (1 : Equiv.Perm (Fin a)) (Equiv.swap i j) =
      Equiv.swap (Fin.natAdd a i) (Fin.natAdd a j) := by
  ext x; rcases finSumFinEquiv.surjective x with ⟨u | v, rfl⟩
  · rw [finSumFinEquiv_apply_left, Equiv.Perm.finSumPerm_apply_castAdd, Equiv.Perm.one_apply,
      Equiv.swap_apply_of_ne_of_ne] <;>
      exact Fin.ne_of_lt (by simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega)
  · rw [finSumFinEquiv_apply_right, Equiv.Perm.finSumPerm_apply_natAdd,
      (Fin.natAdd_injective b a).swap_apply]
private theorem filter_top_transpositionPairs (m : ℕ) :
    (Equiv.Perm.transpositionPairs m).filter (fun w ↦ (⊤ : SimpleGraph (Fin m)).Adj w.1 w.2) =
      Equiv.Perm.transpositionPairs m := by
  ext w; simp only [Finset.mem_filter, Equiv.Perm.mem_transpositionPairs_iff, SimpleGraph.top_adj,
    and_iff_left_iff_imp]; exact ne_of_lt

private theorem mapDomain_qmcGroupElem_top_eq_filter {m n : ℕ}
    (f : Equiv.Perm (Fin m) →* Equiv.Perm (Fin n)) (emb : Fin m → Fin n) (hmono : StrictMono emb)
    (hswap : ∀ i j : Fin m, f (Equiv.swap i j) = Equiv.swap (emb i) (emb j))
    (P : Fin n → Prop) [DecidablePred P] (hP : ∀ v : Fin n, P v ↔ ∃ i : Fin m, emb i = v) :
    MonoidAlgebra.mapDomain f (qmcGroupElem (⊤ : SimpleGraph (Fin m))) =
      ∑ w ∈ (Equiv.Perm.transpositionPairs n).filter (fun w ↦ P w.1 ∧ P w.2),
        (2 : ℂ) • (1 - MonoidAlgebra.of ℂ (Equiv.Perm (Fin n)) (Equiv.swap w.1 w.2)) := by
  rw [qmcGroupElem_def, filter_top_transpositionPairs]
  change (MonoidAlgebra.mapDomainAlgHom ℂ ℂ f) _ = _; rw [map_sum]
  refine Finset.sum_bij (fun w _ ↦ (emb w.1, emb w.2))
    (fun w hw ↦ Finset.mem_filter.mpr ⟨Equiv.Perm.mem_transpositionPairs_iff.mpr
        (hmono (Equiv.Perm.mem_transpositionPairs_iff.mp hw)),
      (hP _).mpr ⟨w.1, rfl⟩, (hP _).mpr ⟨w.2, rfl⟩⟩)
    (fun _ _ _ _ h ↦ Prod.ext (hmono.injective (Prod.mk.inj h).1)
      (hmono.injective (Prod.mk.inj h).2))
    (fun ⟨v1, v2⟩ hv ↦ by
      rcases Finset.mem_filter.mp hv with ⟨hlt, hv1, hv2⟩
      obtain ⟨i, rfl⟩ := (hP v1).mp hv1; obtain ⟨j, rfl⟩ := (hP v2).mp hv2
      exact ⟨(i, j), Equiv.Perm.mem_transpositionPairs_iff.mpr
        (hmono.lt_iff_lt.mp (Equiv.Perm.mem_transpositionPairs_iff.mp hlt)), rfl⟩)
    (fun _ _ ↦ by rw [map_smul, map_sub, map_one, MonoidAlgebra.of_apply,
      MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single, hswap,
      MonoidAlgebra.of_apply])

/-- Group-algebra edge-complement identity for
$K_{p,q,r} = K_n \setminus (K_p \oplus K_q \oplus K_r)$. -/
theorem qmcGroupElem_completeTripartiteGraph (p q r : ℕ) :
    qmcGroupElem (completeTripartiteGraph p q r) =
      qmcGroupElem (⊤ : SimpleGraph (Fin (p + q + r))) -
        (MonoidAlgebra.mapDomain (inlPermHom p q r) (qmcGroupElem (⊤ : SimpleGraph (Fin p))) +
         MonoidAlgebra.mapDomain (midPermHom p q r) (qmcGroupElem (⊤ : SimpleGraph (Fin q))) +
         MonoidAlgebra.mapDomain (inrPermHom p q r) (qmcGroupElem (⊤ : SimpleGraph (Fin r)))) := by
  let e0 (i : Fin p) : Fin (p + q + r) := Fin.castAdd r (Fin.castAdd q i)
  let e1 (i : Fin q) : Fin (p + q + r) := Fin.castAdd r (Fin.natAdd p i)
  let e2 (i : Fin r) : Fin (p + q + r) := Fin.natAdd (p + q) i
  have h0 := mapDomain_qmcGroupElem_top_eq_filter (inlPermHom p q r) e0
    (fun _ _ h ↦ by simp only [e0, Fin.lt_def, Fin.val_castAdd] at h ⊢; exact h)
    (fun i j ↦ by rw [inlPermHom_def, MonoidHom.comp_apply, MonoidHom.inl_apply]; change
      tripartitePermHom p q r (Equiv.swap i j, 1, 1) = _; rw [tripartitePermHom_apply,
        finSumPerm_swap_one, finSumPerm_swap_one])
    (fun v ↦ tripartitePart p q r v = 0) (fun v ↦ tripartitePart_eq_zero_iff.trans
      ⟨fun hv ↦ ⟨⟨v.1, hv⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩)
  have h1 := mapDomain_qmcGroupElem_top_eq_filter (midPermHom p q r) e1
    (fun _ _ h ↦ by simp only [e1, Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at h ⊢; omega)
    (fun i j ↦ by rw [midPermHom_def, MonoidHom.comp_apply, MonoidHom.comp_apply,
      MonoidHom.inl_apply, MonoidHom.inr_apply, tripartitePermHom_apply, finSumPerm_one_swap,
      finSumPerm_swap_one])
    (fun v ↦ tripartitePart p q r v = 1) (fun v ↦ tripartitePart_eq_one_iff.trans
      ⟨fun ⟨_, _⟩ ↦ ⟨⟨v.1 - p, by omega⟩, Fin.ext (by simp [e1]; omega)⟩,
        fun ⟨i, hi⟩ ↦ by rw [← hi]; simp only [e1, Fin.val_castAdd, Fin.val_natAdd]; omega⟩)
  have h2 := mapDomain_qmcGroupElem_top_eq_filter (inrPermHom p q r) e2
    (fun _ _ h ↦ by simp only [e2, Fin.lt_def, Fin.val_natAdd] at h ⊢; omega)
    (fun i j ↦ by rw [inrPermHom_def, MonoidHom.comp_apply, MonoidHom.comp_apply,
      MonoidHom.inr_apply, MonoidHom.inr_apply, tripartitePermHom_apply, Equiv.Perm.finSumPerm_one,
      finSumPerm_one_swap])
    (fun v ↦ tripartitePart p q r v = 2) (fun v ↦ tripartitePart_eq_two_iff.trans
      ⟨fun _ ↦ ⟨⟨v.1 - (p + q), by omega⟩, Fin.ext (by simp [e2]; omega)⟩,
        fun ⟨i, hi⟩ ↦ by rw [← hi]; simp [e2]⟩)
  rw [h0, h1, h2]; classical
  rw [qmcGroupElem_def (completeTripartiteGraph p q r),
    qmcGroupElem_def (⊤ : SimpleGraph (Fin (p + q + r))), filter_top_transpositionPairs]
  simp_rw [Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, eq_sub_iff_add_eq,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_; simp only [completeTripartiteGraph_adj]
  have hcases : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases hcases (tripartitePart p q r w.1) with ha | ha | ha <;>
    rcases hcases (tripartitePart p q r w.2) with hb | hb | hb <;> simp [ha, hb]

/-- Block Hamiltonian decomposition of `qmcGroupElem (completeTripartiteGraph p q r)` on
$V_\lambda$. -/
theorem asAlgebraHom_spechtModuleℂ_qmcGroupElem_completeTripartiteGraph {p q r : ℕ}
    (lam : (p + q + r).Partition) : Representation.asAlgebraHom (TauCeti.spechtModuleℂ lam).ρ
        (qmcGroupElem (completeTripartiteGraph p q r)) = (cliqueEigenvalue lam : ℂ) • LinearMap.id -
      (Representation.asAlgebraHom (TauCeti.spechtModuleℂ lam).ρ
        (MonoidAlgebra.mapDomain (inlPermHom p q r) (qmcGroupElem (⊤ : SimpleGraph (Fin p)))) +
       Representation.asAlgebraHom (TauCeti.spechtModuleℂ lam).ρ
        (MonoidAlgebra.mapDomain (midPermHom p q r) (qmcGroupElem (⊤ : SimpleGraph (Fin q)))) +
       Representation.asAlgebraHom (TauCeti.spechtModuleℂ lam).ρ
        (MonoidAlgebra.mapDomain (inrPermHom p q r) (qmcGroupElem (⊤ : SimpleGraph (Fin r))))) := by
  rw [qmcGroupElem_completeTripartiteGraph, map_sub, map_add, map_add,
    asAlgebraHom_spechtModuleℂ_qmcGroupElem_top]

private theorem psumPart_partition_eq_sum_spechtChar {n : ℕ} (X : Type*) [Fintype X]
    (π : Equiv.Perm (Fin n)) : MvPolynomial.psumPart X ℤ π.partition =
      ∑ l : n.Partition, TauCeti.spechtChar l π • TauCeti.schurPoly X ℤ l := by
  set ρ := (TauCeti.partitionEquivConjClasses n).symm (ConjClasses.mk π)
  have hπ : ConjClasses.mk π = TauCeti.partitionEquivConjClasses n ρ :=
    ((TauCeti.partitionEquivConjClasses n).apply_symm_apply _).symm
  rw [← TauCeti.psumPart_eq_psumPart_partition ℤ hπ,
    TauCeti.psumPart_eq_sum_spechtCharValue_smul_schurPoly]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [TauCeti.spechtCharValue_eq_spechtChar l ρ hπ]

private theorem spechtChar_finSumPerm {a b : ℕ} (kap : (a + b).Partition)
    (σ₁ : Equiv.Perm (Fin a)) (σ₂ : Equiv.Perm (Fin b)) :
    TauCeti.spechtChar kap (Equiv.Perm.finSumPerm σ₁ σ₂) = ∑ mu : a.Partition, ∑ nu : b.Partition,
      (TauCeti.littlewoodRichardsonCoeff mu nu kap : ℤ) *
        TauCeti.spechtChar mu σ₁ * TauCeti.spechtChar nu σ₂ := by
  let X := Fin (a + b); let π := Equiv.Perm.finSumPerm σ₁ σ₂
  have hmul : MvPolynomial.psumPart X ℤ π.partition =
      MvPolynomial.psumPart X ℤ σ₁.partition * MvPolynomial.psumPart X ℤ σ₂.partition := by
    rw [MvPolynomial.psumPart, MvPolynomial.psumPart, MvPolynomial.psumPart,
      Equiv.Perm.parts_partition_finSumPerm, Multiset.map_add, Multiset.prod_add]
  have hexp : MvPolynomial.psumPart X ℤ π.partition =
      ∑ l : (a + b).Partition, (∑ mu : a.Partition, ∑ nu : b.Partition,
        (TauCeti.littlewoodRichardsonCoeff mu nu l : ℤ) *
          TauCeti.spechtChar mu σ₁ * TauCeti.spechtChar nu σ₂) • TauCeti.schurPoly X ℤ l := by
    rw [hmul, psumPart_partition_eq_sum_spechtChar X σ₁, psumPart_partition_eq_sum_spechtChar X σ₂,
      Finset.sum_mul]
    have hprod (mu : a.Partition) (nu : b.Partition) :
        (TauCeti.spechtChar mu σ₁ • TauCeti.schurPoly X ℤ mu) *
          (TauCeti.spechtChar nu σ₂ • TauCeti.schurPoly X ℤ nu) =
        ∑ l : (a + b).Partition, ((TauCeti.littlewoodRichardsonCoeff mu nu l : ℤ) *
          TauCeti.spechtChar mu σ₁ * TauCeti.spechtChar nu σ₂ : ℤ) • TauCeti.schurPoly X ℤ l := by
      rw [smul_mul_smul_comm, TauCeti.schurPoly_mul_schurPoly_eq_sum_littlewoodRichardsonCoeff X
        (R := ℤ) mu nu, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [← natCast_zsmul, smul_smul]; congr 1; ring
    simp_rw [Finset.mul_sum, hprod]; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext nu; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_comm]; simp_rw [Finset.sum_smul]
  let P : TauCeti.symmetricHomogeneousSubmodule X ℤ (a + b) :=
    ⟨MvPolynomial.psumPart X ℤ π.partition, by simpa [X, Fintype.card_fin] using
      TauCeti.psumPart_mem_symmetricHomogeneousSubmodule (σ := X) ℤ π.partition⟩
  have hcard : kap.parts.card ≤ Fintype.card X := by rw [Fintype.card_fin]; exact kap.card_parts_le
  exact (TauCeti.schurPolyBasis_repr_of_coe_eq_sum (p := P)
      (psumPart_partition_eq_sum_spechtChar X π) ⟨kap, hcard⟩).symm.trans
    (TauCeti.schurPolyBasis_repr_of_coe_eq_sum (p := P) hexp ⟨kap, hcard⟩)

private theorem spechtChar_tripartitePermHom {p q r : ℕ} (lam : (p + q + r).Partition)
    (σ₁ : Equiv.Perm (Fin p)) (σ₂ : Equiv.Perm (Fin q)) (σ₃ : Equiv.Perm (Fin r)) :
    TauCeti.spechtChar lam (tripartitePermHom p q r (σ₁, σ₂, σ₃)) =
      ∑ mu : p.Partition, ∑ nu : q.Partition, ∑ zeta : r.Partition,
        (iteratedLRCoeff lam mu nu zeta : ℤ) *
          TauCeti.spechtChar mu σ₁ * TauCeti.spechtChar nu σ₂ * TauCeti.spechtChar zeta σ₃ := by
  rw [tripartitePermHom_apply, spechtChar_finSumPerm]
  simp_rw [spechtChar_finSumPerm, Finset.mul_sum, Finset.sum_mul, iteratedLRCoeff_def,
    Nat.cast_sum, Nat.cast_mul, Finset.sum_mul]; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext zeta; rw [Finset.sum_comm]; arg 2; ext mu; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

/-- 3-fold Littlewood–Richardson branching rule for restricting $V_\lambda$ along
$S_p \times S_q \times S_r \hookrightarrow S_{p+q+r}$. -/
theorem nonempty_iso_res_tripartitePermHom_spechtModuleℂ {p q r : ℕ}
    (lam : (p + q + r).Partition) : Nonempty
      ((Action.res (FGModuleCat ℂ) (tripartitePermHom p q r)).obj (TauCeti.spechtModuleℂ lam) ≅
        FDRep.of (Representation.directSum fun i : Σ t : p.Partition × q.Partition × r.Partition,
            Fin (iteratedLRCoeff lam t.1 t.2.1 t.2.2) ↦
          Representation.externalTensor ((TauCeti.spechtModuleℂ i.1.1).ρ :
              Representation ℂ (Equiv.Perm (Fin p)) (TauCeti.spechtModuleℂ i.1.1).V)
            (Representation.externalTensor ((TauCeti.spechtModuleℂ i.1.2.1).ρ :
                Representation ℂ (Equiv.Perm (Fin q)) (TauCeti.spechtModuleℂ i.1.2.1).V)
              ((TauCeti.spechtModuleℂ i.1.2.2).ρ :
                Representation ℂ (Equiv.Perm (Fin r)) (TauCeti.spechtModuleℂ i.1.2.2).V)))) := by
  apply FDRep.nonempty_iso_of_character_eq; funext ⟨σ₁, σ₂, σ₃⟩
  change (TauCeti.spechtModuleℂ lam).character (tripartitePermHom p q r (σ₁, σ₂, σ₃)) = _
  rw [TauCeti.character_spechtModuleℂ_intCast, spechtChar_tripartitePermHom,
    FDRep.character_of, Representation.char_directSum]
  simp only [Representation.char_externalTensor, FDRep.character_ρ,
    TauCeti.character_spechtModuleℂ_intCast, Fintype.sum_sigma, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul, Fintype.sum_prod_type]; push_cast
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem asAlgebraHom_mapDomain {G H V : Type*} [Group G] [Group H]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (f : H →* G) (x : MonoidAlgebra ℂ H) :
    ρ.asAlgebraHom (MonoidAlgebra.mapDomain f x) = Representation.asAlgebraHom (ρ.comp f) x := by
  rw [Representation.asAlgebraHom_def, Representation.asAlgebraHom_def,
    MonoidAlgebra.lift_mapDomain]
private theorem asAlgebraHom_externalTensor_inl {G H V W : Type*} [Group G] [Group H]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ G V)
    (σ : Representation ℂ H W) (x : MonoidAlgebra ℂ G) (c : ℂ)
    (hx : ρ.asAlgebraHom x = c • LinearMap.id) :
    (ρ.externalTensor σ).asAlgebraHom (MonoidAlgebra.mapDomain (MonoidHom.inl G H) x) =
      c • LinearMap.id := by
  let τ : Representation ℂ G (V ⊗[ℂ] W) := (ρ.externalTensor σ).comp (MonoidHom.inl G H)
  rw [asAlgebraHom_mapDomain]
  have htmul (x' : MonoidAlgebra ℂ G) : ∀ (v : V) (w : W),
      τ.asAlgebraHom x' (v ⊗ₜ[ℂ] w) = (ρ.asAlgebraHom x' v) ⊗ₜ[ℂ] w :=
    MonoidAlgebra.induction_linear x' (fun _ _ ↦ by simp)
      (fun _ _ ha hb v w ↦ by rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
        ha v w, hb v w, TensorProduct.add_tmul])
      (fun g r v w ↦ by
        have h1 : (σ 1) w = w := by simp
        rw [Representation.asAlgebraHom_single, Representation.asAlgebraHom_single,
          LinearMap.smul_apply, LinearMap.smul_apply]; change r • ((ρ.externalTensor σ) (g, 1))
            (v ⊗ₜ[ℂ] w) = (r • (ρ g) v) ⊗ₜ[ℂ] w
        rw [Representation.externalTensor_apply_tmul, h1, TensorProduct.smul_tmul'])
  exact TensorProduct.ext' fun v w ↦ by rw [htmul x v w, hx]; simp [TensorProduct.smul_tmul']
private theorem asAlgebraHom_externalTensor_inr {G H V W : Type*} [Group G] [Group H]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ G V)
    (σ : Representation ℂ H W) (y : MonoidAlgebra ℂ H) (c : ℂ)
    (hy : σ.asAlgebraHom y = c • LinearMap.id) :
    (ρ.externalTensor σ).asAlgebraHom (MonoidAlgebra.mapDomain (MonoidHom.inr G H) y) =
      c • LinearMap.id := by
  let τ : Representation ℂ H (V ⊗[ℂ] W) := (ρ.externalTensor σ).comp (MonoidHom.inr G H)
  rw [asAlgebraHom_mapDomain]
  have htmul (y' : MonoidAlgebra ℂ H) : ∀ (v : V) (w : W),
      τ.asAlgebraHom y' (v ⊗ₜ[ℂ] w) = v ⊗ₜ[ℂ] (σ.asAlgebraHom y' w) :=
    MonoidAlgebra.induction_linear y' (fun _ _ ↦ by simp)
      (fun _ _ ha hb v w ↦ by rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
        ha v w, hb v w, TensorProduct.tmul_add])
      (fun h r v w ↦ by
        have h1 : (ρ 1) v = v := by simp
        rw [Representation.asAlgebraHom_single, Representation.asAlgebraHom_single,
          LinearMap.smul_apply, LinearMap.smul_apply]; change r • ((ρ.externalTensor σ) (1, h))
            (v ⊗ₜ[ℂ] w) = v ⊗ₜ[ℂ] (r • (σ h) w)
        rw [Representation.externalTensor_apply_tmul, h1, TensorProduct.tmul_smul])
  exact TensorProduct.ext' fun v w ↦ by rw [htmul y v w, hy]; simp
private theorem hasEigenvalue_smul_id_iff {U : Type*} [AddCommGroup U] [Module ℂ U] [Nontrivial U]
    (c z : ℂ) : Module.End.HasEigenvalue (c • (LinearMap.id : Module.End ℂ U)) z ↔ z = c := by
  simp only [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff, Module.End.mem_eigenspace_iff,
    LinearMap.smul_apply, LinearMap.id_apply]
  refine ⟨fun ⟨u, hu, hu_ne⟩ ↦ smul_left_injective ℂ hu_ne hu.symm, ?_⟩
  rintro rfl; obtain ⟨u, hu⟩ := exists_ne (0 : U); exact ⟨u, rfl, hu⟩

/-- Eigenvalues of `qmcGroupElem (completeTripartiteGraph p q r)` on $V_\lambda$. -/
theorem hasEigenvalue_spechtModuleℂ_qmcGroupElem_completeTripartiteGraph_iff
    {p q r : ℕ} (lam : (p + q + r).Partition) (z : ℂ) :
    (Representation.asAlgebraHom (TauCeti.spechtModuleℂ lam).ρ
        (qmcGroupElem (completeTripartiteGraph p q r))).HasEigenvalue z ↔
      ∃ (mu : p.Partition) (nu : q.Partition) (zeta : r.Partition),
        IsValidLRTuple lam mu nu zeta ∧ z = (xiValue lam mu nu zeta : ℂ) := by
  let ι := Σ t : p.Partition × q.Partition × r.Partition, Fin (iteratedLRCoeff lam t.1 t.2.1 t.2.2)
  let σ (i : ι) :=
    (spechtRepℂ i.1.1).externalTensor ((spechtRepℂ i.1.2.1).externalTensor (spechtRepℂ i.1.2.2))
  let τ : Representation ℂ (Equiv.Perm (Fin p) × Equiv.Perm (Fin q) × Equiv.Perm (Fin r))
      (TauCeti.spechtModuleℂ lam).V := (spechtRepℂ lam).comp (tripartitePermHom p q r)
  obtain ⟨iso⟩ := nonempty_iso_res_tripartitePermHom_spechtModuleℂ lam
  obtain ⟨e⟩ : Nonempty (τ.Equiv (Representation.directSum σ)) :=
    TauCeti.nonempty_fdRepIso_iff.mp ⟨iso⟩
  let b : MonoidAlgebra ℂ (Equiv.Perm (Fin p) × Equiv.Perm (Fin q) × Equiv.Perm (Fin r)) :=
    (cliqueEigenvalue lam : ℂ) • 1 -
      (MonoidAlgebra.mapDomain (MonoidHom.inl _ _) (qmcGroupElem (⊤ : SimpleGraph (Fin p))) +
       MonoidAlgebra.mapDomain (MonoidHom.inr _ _)
         (MonoidAlgebra.mapDomain (MonoidHom.inl _ _) (qmcGroupElem (⊤ : SimpleGraph (Fin q)))) +
       MonoidAlgebra.mapDomain (MonoidHom.inr _ _)
         (MonoidAlgebra.mapDomain (MonoidHom.inr _ _) (qmcGroupElem (⊤ : SimpleGraph (Fin r)))))
  have hact : Representation.asAlgebraHom (TauCeti.spechtModuleℂ lam).ρ
      (qmcGroupElem (completeTripartiteGraph p q r)) = τ.asAlgebraHom b := by
    dsimp only [b, τ]
    rw [asAlgebraHom_spechtModuleℂ_qmcGroupElem_completeTripartiteGraph, map_sub, map_smul,
      map_one, Module.End.one_eq_id, map_add, map_add, ← asAlgebraHom_mapDomain,
      ← asAlgebraHom_mapDomain, ← asAlgebraHom_mapDomain, inlPermHom_def, midPermHom_def,
      inrPermHom_def]
    simp only [MonoidHom.coe_comp, ← MonoidAlgebra.mapDomain_mapDomain]
  have hσ (i : ι) : (σ i).asAlgebraHom b =
      (xiValue lam i.1.1 i.1.2.1 i.1.2.2 : ℂ) • LinearMap.id := by
    have h1 := asAlgebraHom_externalTensor_inl (spechtRepℂ i.1.1)
      ((spechtRepℂ i.1.2.1).externalTensor (spechtRepℂ i.1.2.2)) _ _
      (asAlgebraHom_spechtModuleℂ_qmcGroupElem_top i.1.1)
    have h2 := asAlgebraHom_externalTensor_inr (spechtRepℂ i.1.1)
      ((spechtRepℂ i.1.2.1).externalTensor (spechtRepℂ i.1.2.2)) _ _
      (asAlgebraHom_externalTensor_inl (spechtRepℂ i.1.2.1) (spechtRepℂ i.1.2.2) _ _
        (asAlgebraHom_spechtModuleℂ_qmcGroupElem_top i.1.2.1))
    have h3 := asAlgebraHom_externalTensor_inr (spechtRepℂ i.1.1)
      ((spechtRepℂ i.1.2.1).externalTensor (spechtRepℂ i.1.2.2)) _ _
      (asAlgebraHom_externalTensor_inr (spechtRepℂ i.1.2.1) (spechtRepℂ i.1.2.2) _ _
        (asAlgebraHom_spechtModuleℂ_qmcGroupElem_top i.1.2.2))
    dsimp only [b, σ]
    rw [map_sub, map_smul, map_one, Module.End.one_eq_id, map_add, map_add, h1, h2, h3,
      ← add_smul, ← add_smul, ← sub_smul, xiValue_def]; congr 1; push_cast; ring
  have hnt (i : ι) : Nontrivial ((TauCeti.spechtModuleℂ i.1.1).V ⊗[ℂ]
      ((TauCeti.spechtModuleℂ i.1.2.1).V ⊗[ℂ] (TauCeti.spechtModuleℂ i.1.2.2).V)) := by
    refine Module.nontrivial_of_finrank_pos (R := ℂ) ?_
    rw [Module.finrank_tensorProduct, Module.finrank_tensorProduct, TauCeti.finrank_spechtModuleℂ,
      TauCeti.finrank_spechtModuleℂ, TauCeti.finrank_spechtModuleℂ]
    exact mul_pos (TauCeti.finrank_spechtModule_pos i.1.1)
      (mul_pos (TauCeti.finrank_spechtModule_pos i.1.2.1)
        (TauCeti.finrank_spechtModule_pos i.1.2.2))
  rw [hact, hasEigenvalue_of_equiv_directSum e b z]
  refine ⟨fun ⟨i, hz⟩ ↦ ?_, fun ⟨mu, nu, zeta, hval, hz⟩ ↦ ?_⟩
  · have _ := hnt i; rw [hσ i, hasEigenvalue_smul_id_iff] at hz
    exact ⟨i.1.1, i.1.2.1, i.1.2.2, (isValidLRTuple_iff _ _ _ _).mpr (Fin.pos i.2).ne', hz⟩
  · let i : ι := ⟨(mu, nu, zeta), ⟨0, Nat.pos_of_ne_zero ((isValidLRTuple_iff _ _ _ _).mp hval)⟩⟩
    have _ := hnt i; exact ⟨i, by rw [hσ i, hasEigenvalue_smul_id_iff]; exact hz⟩

/-- Exact spectrum of `qmcHamiltonian d (completeTripartiteGraph p q r)` via valid LR tuples
$(\lambda, \mu, \nu, \zeta)$ with $\mathrm{ht}(\lambda) \le d$ and eigenvalue
`xiValue lam mu nu zeta`. -/
theorem hasEigenvalue_qmcHamiltonian_completeTripartiteGraph_iff (d p q r : ℕ) (z : ℂ) :
    (qmcHamiltonian d (completeTripartiteGraph p q r)).HasEigenvalue z ↔
      ∃ (lam : (p + q + r).Partition) (mu : p.Partition) (nu : q.Partition) (zeta : r.Partition),
        partitionHeight lam ≤ d ∧ IsValidLRTuple lam mu nu zeta ∧
          z = (xiValue lam mu nu zeta : ℂ) := by
  rw [← permTensorActionAlgHom_qmcGroupElem, hasEigenvalue_permTensorActionAlgHom_iff]
  refine ⟨fun ⟨lam, hht, hz⟩ ↦ ?_, fun ⟨lam, mu, nu, zeta, hht, hval, hz⟩ ↦ ?_⟩
  · obtain ⟨mu, nu, zeta, hval, hz⟩ :=
      (hasEigenvalue_spechtModuleℂ_qmcGroupElem_completeTripartiteGraph_iff lam z).mp hz
    exact ⟨lam, mu, nu, zeta, hht, hval, hz⟩
  · exact ⟨lam, hht, (hasEigenvalue_spechtModuleℂ_qmcGroupElem_completeTripartiteGraph_iff
      lam z).mpr ⟨mu, nu, zeta, hval, hz⟩⟩

/-- Maximum eigenvalue characterization (`IsGreatest`) for `qmcHamiltonian d (K_{p,q,r})` from
attainment and upper bound on `xiValue` over valid LR tuples of height at most $d$. -/
theorem isGreatest_qmcHamiltonian_completeTripartiteGraph_of_xiValue {d p q r : ℕ} {M : ℤ}
    (hatt : ∃ (lam : (p + q + r).Partition) (mu : p.Partition) (nu : q.Partition)
        (zeta : r.Partition),
      partitionHeight lam ≤ d ∧ IsValidLRTuple lam mu nu zeta ∧ xiValue lam mu nu zeta = M)
    (hub : ∀ (lam : (p + q + r).Partition) (mu : p.Partition) (nu : q.Partition)
        (zeta : r.Partition),
      partitionHeight lam ≤ d → IsValidLRTuple lam mu nu zeta → xiValue lam mu nu zeta ≤ M) :
    IsGreatest
      {μ : ℝ | (qmcHamiltonian d (completeTripartiteGraph p q r)).HasEigenvalue (μ : ℂ)}
      (M : ℝ) := by
  refine ⟨?_, fun μ hμ ↦ ?_⟩
  · obtain ⟨lam, mu, nu, zeta, hht, hval, hM⟩ := hatt
    rw [Set.mem_ofPred_eq, hasEigenvalue_qmcHamiltonian_completeTripartiteGraph_iff]
    exact ⟨lam, mu, nu, zeta, hht, hval, by rw [← hM]; norm_cast⟩
  · rw [Set.mem_ofPred_eq, hasEigenvalue_qmcHamiltonian_completeTripartiteGraph_iff] at hμ
    obtain ⟨lam, mu, nu, zeta, hht, hval, hμ_eq⟩ := hμ
    rw [Complex.ofReal_inj.mp (hμ_eq.trans (by norm_cast))]
    exact_mod_cast hub lam mu nu zeta hht hval

/-- Exact formula for `qmcMaxEigenvalue d (completeTripartiteGraph p q r)` from attainment and
upper bound on `xiValue` over valid LR tuples of height at most $d$. -/
theorem qmcMaxEigenvalue_completeTripartiteGraph_eq {d p q r : ℕ} {M : ℤ}
    (hatt : ∃ (lam : (p + q + r).Partition) (mu : p.Partition) (nu : q.Partition)
        (zeta : r.Partition),
      partitionHeight lam ≤ d ∧ IsValidLRTuple lam mu nu zeta ∧ xiValue lam mu nu zeta = M)
    (hub : ∀ (lam : (p + q + r).Partition) (mu : p.Partition) (nu : q.Partition)
        (zeta : r.Partition),
      partitionHeight lam ≤ d → IsValidLRTuple lam mu nu zeta → xiValue lam mu nu zeta ≤ M) :
    qmcMaxEigenvalue d (completeTripartiteGraph p q r) = (M : ℝ) := by
  rw [qmcMaxEigenvalue_def]
  exact (isGreatest_qmcHamiltonian_completeTripartiteGraph_of_xiValue hatt hub).csSup_eq

/-! ### Section 4: Remark 2.7 (`swaps2.tex:553-555`) — Solution for $d = 1$ -/
private theorem rowLen_ofPartition_indiscrete (a i : ℕ) :
    (YoungDiagram.ofPartition (Nat.Partition.indiscrete a)).rowLen i =
      if i = 0 then a else 0 := by
  rcases i with _ | k
  · rw [← YoungDiagram.card_eq_rowLen_of_colLen_le_one
      (YoungDiagram.colLen_ofPartition_indiscrete_le_one a), YoungDiagram.card_ofPartition]; simp
  · simp [YoungDiagram.rowLen_eq_zero_of_colLen_le
      ((YoungDiagram.colLen_ofPartition_indiscrete_le_one a).trans (Nat.le_add_left 1 k))]
/-- Every single-row partition $(m) = \mathrm{indiscrete}\ m$ has height at most $1$. -/
theorem partitionHeight_indiscrete_le_one (m : ℕ) :
    partitionHeight (Nat.Partition.indiscrete m) ≤ 1 := by
  rw [partitionHeight_def]; exact YoungDiagram.colLen_ofPartition_indiscrete_le_one m
/-- Any partition $\lambda \vdash m$ of height at most $1$ equals `Nat.Partition.indiscrete m`. -/
theorem eq_indiscrete_of_partitionHeight_le_one {m : ℕ} {lam : m.Partition}
    (hlam : partitionHeight lam ≤ 1) : lam = Nat.Partition.indiscrete m := by
  have hcol : (YoungDiagram.ofPartition lam).colLen 0 ≤ 1 := partitionHeight_def lam ▸ hlam
  apply YoungDiagram.ofPartition_injective; apply YoungDiagram.ext
  rw [YoungDiagram.cells_eq_of_colLen_le_one hcol,
    YoungDiagram.cells_eq_of_colLen_le_one (YoungDiagram.colLen_ofPartition_indiscrete_le_one m),
    ← YoungDiagram.card_eq_rowLen_of_colLen_le_one hcol, YoungDiagram.card_ofPartition,
    rowLen_ofPartition_indiscrete m 0, ite_eq_left rfl]
private theorem interlacedBy_indiscrete_add (a b : ℕ) :
    (YoungDiagram.ofPartition (Nat.Partition.indiscrete (a + b))).InterlacedBy
      (YoungDiagram.ofPartition (Nat.Partition.indiscrete a)) := by
  rw [YoungDiagram.interlacedBy_iff]
  rintro (_ | k) <;> (rw [rowLen_ofPartition_indiscrete, rowLen_ofPartition_indiscrete,
    rowLen_ofPartition_indiscrete]; simp)
/-- The single-row tuple $((p + q + r), (p), (q), (r))$ is a valid Littlewood–Richardson tuple. -/
theorem isValidLRTuple_indiscrete (p q r : ℕ) :
    IsValidLRTuple (Nat.Partition.indiscrete (p + q + r)) (Nat.Partition.indiscrete p)
      (Nat.Partition.indiscrete q) (Nat.Partition.indiscrete r) := by
  have hlr (x y : ℕ) : TauCeti.littlewoodRichardsonCoeff (Nat.Partition.indiscrete x)
      (Nat.Partition.indiscrete y) (Nat.Partition.indiscrete (x + y)) = 1 := by
    rw [← TauCeti.finrank_hom_spechtModuleℂ_outerTensorInd,
      TauCeti.finrank_hom_spechtModuleℂ_outerTensorInd_indiscrete,
      ite_eq_left (interlacedBy_indiscrete_add x y)]
  rw [isValidLRTuple_iff, iteratedLRCoeff_def]
  exact (lt_of_lt_of_le (by rw [hlr p q, hlr (p + q) r]; decide)
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ (Nat.Partition.indiscrete (p + q))))).ne'

/-- For $d = 1$, `qmcMaxEigenvalue 1 (completeTripartiteGraph p q r) = 0`, attained at the
single-row tuple $((p + q + r), (p), (q), (r))$. -/
@[simp]
theorem qmcMaxEigenvalue_one_completeTripartiteGraph (p q r : ℕ) :
    qmcMaxEigenvalue 1 (completeTripartiteGraph p q r) = 0 := by
  simpa using qmcMaxEigenvalue_completeTripartiteGraph_eq (d := 1) (M := 0)
    ⟨Nat.Partition.indiscrete (p + q + r), Nat.Partition.indiscrete p, Nat.Partition.indiscrete q,
      Nat.Partition.indiscrete r, partitionHeight_indiscrete_le_one _,
      isValidLRTuple_indiscrete p q r, by rw [xiValue_indiscrete, cliqueEigenvalue_indiscrete]⟩
    (fun lam mu nu zeta hht _ ↦ by
      rw [eq_indiscrete_of_partitionHeight_le_one hht, xiValue_def, cliqueEigenvalue_indiscrete]
      linarith [cliqueEigenvalue_nonneg mu, cliqueEigenvalue_nonneg nu,
        cliqueEigenvalue_nonneg zeta])

end Papers.arxiv_2512_03740
