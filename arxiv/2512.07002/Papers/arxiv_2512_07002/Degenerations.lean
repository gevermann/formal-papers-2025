module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdenacer Makhlouf, Andrés
   Pérez-Rodríguez, "On formal deformations and degenerations of evolution algebras",
   arXiv:2512.07002, https://arxiv.org/abs/2512.07002v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.EvolutionAlgebra.Automorphism
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.List.Lex
public import Papers.arxiv_2512_07002.Defs
public import Papers.arxiv_2512_07002.DegenerationDefs

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Formal Degenerations, Semicontinuity Invariants, and Non-Transitivity

Sections 5.0 and 5.1 of Makhlouf and Pérez-Rodríguez (`arXiv:2512.07002`, v1) under standard Lean
axioms:
- **Example 5.5 & Proposition 5.6** (lines 675–686): `LaurentBasisChange.toFormalDeformation`,
  `LaurentBasisChange.nonempty_algEquiv_of_mem_Ioc`, `matrixDegeneratesTo_zero`, and
  `formalDegeneration_abelian`.
- **Proposition 5.7 & sharp cohomology repairs** (lines 689–733):
  `finrank_annihilator_le_of_degeneration`, `finrank_upperAnnihilatingSeries_le_of_degeneration`,
  `annihilatingStep_le_of_degeneration`, `annihilatingType_lex_le_of_degeneration`,
  `finrank_squareSubmodule_le_of_degeneration`, `finrank_range_coboundaryMap_le_of_degeneration`,
  `finrank_derivation_le_of_degeneration`, `finrank_coboundarySubmodule_le_of_matrixDegeneratesTo`,
  `finrank_secondCohomology_le_of_matrixDegeneratesTo`, `matE2ToMatE1_degeneration_and_dom`,
  `counterexample_prop5_7_iv_v`, `not_forall_finrank_coboundarySubmodule_antitone`, and
  `not_forall_finrank_secondCohomology_mono` ($I_3 \to \mathrm{diag}(0, 1, 1)$ refuting literal
  (iv)–(v); see README.md ## Formalization Notes).
- **Example 5.8 & Remark 5.9** (lines 737–789): `example5_8_mu1_degeneratesTo_mu2`,
  `example5_8_mu2_degeneratesTo_mu3`, `example5_8_not_formalDegeneration_mu1_mu3`,
  `not_transitive_formalDegeneration`, `remark5_9_not_isNaturalBasisChange_comp`,
  `remark5_9_isNaturalBasisChange_comp`, and `remark5_9_not_tendsto_comp`.
-/

public section

open scoped NonUnitalAlgEquiv

namespace Papers.arxiv_2512_07002

open EvolutionAlgebra

/-! ### 1. Laurent basis changes, Proposition 5.6, and Example 5.5 -/

section LaurentAndAbelian

/-- Formal evolution deformation of `OfMatrix L` induced by `LaurentBasisChange M L` (Prop. 5.6). -/
noncomputable def LaurentBasisChange.toFormalDeformation {n : ℕ} {K : Type*} [RCLike K]
    {M L : Matrix (Fin n) (Fin n) K} (d : LaurentBasisChange M L) :
    FormalDeformation (stdBasis L) where
  term k := ((cocycleMatrixEquiv (stdBasis L)).symm (Matrix.of fun i j ↦ (d.poly i j).coeff k)).1
  term_zero := by
    refine cocycle_ext_basis (((cocycleMatrixEquiv (stdBasis L)).symm _).2)
      (mem_cocycleSubmodule_iff.mpr fun i j hij ↦ isNaturalBasis_stdBasis L i j hij) fun i ↦ ?_
    rw [cocycleMatrixEquiv_symm_apply_same]; simp_rw [Matrix.of_apply, d.coeff_zero]
    exact ((mul_self_eq_sum_structureMatrix (stdBasis L) i).trans
      (by rw [structureMatrix_stdBasis])).symm
  natural i j hij := by
    ext k; rw [FormalSeriesModule.coeff_formalBracket_inl, FormalSeriesModule.coeff_zero]
    exact cocycleMatrixEquiv_symm_apply_ne (stdBasis L) _ hij

@[simp] theorem LaurentBasisChange.toFormalDeformation_structureCoeff {n : ℕ} {K : Type*}
    [RCLike K] {M L : Matrix (Fin n) (Fin n) K} (d : LaurentBasisChange M L) (k : ℕ) :
    d.toFormalDeformation.structureCoeff k = Matrix.of fun i j ↦ (d.poly i j).coeff k := by
  ext i j
  have h := cocycleMatrixEquiv_apply (stdBasis L)
    ((cocycleMatrixEquiv (stdBasis L)).symm (Matrix.of fun a b ↦ (d.poly a b).coeff k)) i j
  rw [LinearEquiv.apply_symm_apply, Matrix.of_apply] at h
  exact (FormalDeformation.structureCoeff_apply _ _ _ _).trans h.symm

/-- **Proposition 5.6**: for `d : LaurentBasisChange M L`, `d.toFormalDeformation` is a polynomial
formal deformation of `OfMatrix L` whose evaluation at any $t \in (0, 1]$ is isomorphic to
`OfMatrix M`. -/
theorem LaurentBasisChange.nonempty_algEquiv_of_mem_Ioc {n : ℕ} {K : Type*} [RCLike K]
    {M L : Matrix (Fin n) (Fin n) K} (d : LaurentBasisChange M L) {t : ℝ}
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ N : ℕ, (∀ k > N, d.toFormalDeformation.term k = 0) ∧
      Nonempty (OfMatrix M ≃ₙₐ[K] OfMatrix (Matrix.of fun i j ↦ ∑ k ∈ Finset.range (N + 1),
        d.toFormalDeformation.structureCoeff k i j * (algebraMap ℝ K t) ^ k)) := by
  let N : ℕ := Finset.univ.sup fun p : Fin n × Fin n ↦ (d.poly p.1 p.2).natDegree
  refine ⟨N, fun k hk ↦ ?_, ?_⟩
  · have hmat : (Matrix.of fun i j ↦ (d.poly i j).coeff k) = 0 := by
      ext i j; exact Polynomial.coeff_eq_zero_of_natDegree_lt <| lt_of_le_of_lt
        (Finset.le_sup (f := fun p : Fin n × Fin n ↦ (d.poly p.1 p.2).natDegree)
          (Finset.mem_univ (i, j))) hk
    change ((cocycleMatrixEquiv (stdBasis L)).symm (Matrix.of fun i j ↦ (d.poly i j).coeff k)).1 = 0
    rw [hmat, map_zero, Submodule.coe_zero]
  · have hsum : (Matrix.of fun i j ↦ ∑ k ∈ Finset.range (N + 1),
        d.toFormalDeformation.structureCoeff k i j * (algebraMap ℝ K t) ^ k) =
          basisChangeMatrix M (d.g t) := by
      ext i j; rw [Matrix.of_apply, d.basisChange_eq_eval t ht i j,
        Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le <|
          Finset.le_sup (f := fun p : Fin n × Fin n ↦ (d.poly p.1 p.2).natDegree)
            (Finset.mem_univ (i, j)))]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [d.toFormalDeformation_structureCoeff]; rfl
    exact ⟨hsum ▸ basisChangeAlgEquiv M (d.g t) (d.natural t ht)⟩

/-- Every structure matrix $M \in M_n(K)$ degenerates to $0$ via $g_t = t^{-1} I_n$ (Ex. 5.5). -/
theorem matrixDegeneratesTo_zero {n : ℕ} {K : Type*} [RCLike K]
    (M : Matrix (Fin n) (Fin n) K) : MatrixDegeneratesTo M 0 :=
  (diagLaurent M 0 (fun _ ↦ -1) (fun _ _ _ ↦ by omega) (fun _ _ ↦ by simp)).matrixDegeneratesTo

/-- Any finite-dimensional evolution $K$-algebra degenerates to any abelian $K$-algebra of the same
dimension (Example 5.5). -/
theorem formalDegeneration_abelian {K A B : Type*} [RCLike K]
    [NonUnitalNonAssocRing A] [Module K A] [FiniteDimensional K A]
    [NonUnitalNonAssocRing B] [Module K B] [FiniteDimensional K B]
    (hA : IsEvolutionAlgebra K A) (hdim : Module.finrank K A = Module.finrank K B)
    (hB : ∀ x y : B, x * y = 0) : FormalDegeneration K A B := by
  classical
  obtain ⟨s, b, hb⟩ := hA
  have : Finite s := Module.Finite.finite_basis b
  let _ : Fintype s := Fintype.ofFinite s
  let e := (Fintype.equivFin s).trans (finCongr (Module.finrank_eq_card_basis b).symm)
  let bB := (Module.finBasis K B).reindex (finCongr hdim.symm)
  have hmatB : structureMatrix bB = 0 := by ext i j; simp [structureMatrix_apply, hB]
  exact (formalDegeneration_iff K A B).mpr ⟨Module.finrank K A, b.reindex e, bB,
    fun i j hij ↦ by
      simpa [Module.Basis.reindex_apply] using hb _ _ fun h ↦ hij (e.symm.injective h),
    fun i j _ ↦ hB (bB i) (bB j), hmatB ▸ matrixDegeneratesTo_zero _⟩

end LaurentAndAbelian

/-! ### 2. Dimension invariants, annihilating type, and repaired cohomology bounds (Prop. 5.7) -/

section DegenerationInvariants

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem stdBasis_mul_coord {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) (u : OfMatrix M) (m k : Fin n) :
    (stdBasis M m * u) k = u m * M m k := by
  rw [ofMatrix_mul_apply, Finset.sum_eq_single m (fun l _ hlm ↦ by simp [stdBasis_apply, hlm])
    (fun hm ↦ (hm (Finset.mem_univ m)).elim)]; simp [mul_comm]

private theorem exists_frequently_of_finite {α β : Type*} [Finite α] {F : Filter β} [F.NeBot]
    {p : β → Prop} (hp : ∀ᶠ t in F, p t) (f : β → α) : ∃ a : α, ∃ᶠ t in F, p t ∧ f t = a := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  by_contra hall; push Not at hall
  have hnone : ∀ᶠ t in F, ∀ a ∈ (Finset.univ : Finset α), ¬ (p t ∧ f t = a) :=
    Filter.eventually_all_finset Finset.univ |>.mpr fun a _ ↦ by
      simpa [Filter.Frequently] using hall a
  have hfalse : ∀ᶠ _ in F, False := by
    filter_upwards [hp, hnone] with t hpt ht using ht (f t) (Finset.mem_univ _) ⟨hpt, rfl⟩
  exact ‹F.NeBot›.1 (Filter.eventually_false_iff_eq_bot.mp hfalse)

private theorem eq_of_tendsto_of_frequently_eq {α β : Type*} [TopologicalSpace α] [T1Space α]
    {F : Filter β} {f : β → α} {x c : α} (htend : Filter.Tendsto f F (nhds x))
    (hfreq : ∃ᶠ t in F, f t = c) : x = c := by
  by_contra hne
  exact hfreq (htend.eventually (isClosed_singleton.isOpen_compl.mem_nhds hne))

private theorem finrank_span_le_of_tendsto {ι κ K : Type*} [Finite ι] [Finite κ] [RCLike K]
    {F : Filter ℝ} {v : ℝ → ι → (κ → K)} {w : ι → (κ → K)}
    (htend : ∀ i : ι, ∀ j : κ, Filter.Tendsto (fun t ↦ v t i j) F (nhds (w i j))) :
    ∀ᶠ t in F, Module.finrank K (Submodule.span K (Set.range w)) ≤
      Module.finrank K (Submodule.span K (Set.range (v t))) := by
  let _ : Fintype κ := Fintype.ofFinite κ
  obtain ⟨γ, a, hinj, hspan, hli⟩ := exists_linearIndependent' K w
  have : Finite γ := Finite.of_injective a hinj
  let _ : Fintype γ := Fintype.ofFinite γ
  have htend_sub : Filter.Tendsto (fun t ↦ v t ∘ a) F (nhds (w ∘ a)) :=
    tendsto_pi_nhds.mpr fun k ↦ tendsto_pi_nhds.mpr fun j ↦ htend (a k) j
  filter_upwards [htend_sub.eventually hli.eventually] with t hli_t
  rw [← hspan, finrank_span_eq_card hli, ← finrank_span_eq_card hli_t]
  exact Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range a (v t)))

private theorem list_map_range_le_of_step {r : ℕ} {f g : ℕ → ℕ}
    (hstep : ∀ k < r, (∀ i < k, f i = g i) → f k ≤ g k) :
    (List.range r).map f ≤ (List.range r).map g := by
  suffices haux : ∀ s m : ℕ, s + m = r → (∀ i < s, f i = g i) →
      (List.range' s m).map f ≤ (List.range' s m).map g by
    rw [List.range_eq_range']; exact haux 0 r (zero_add r) fun _ hi ↦ (Nat.not_lt_zero _ hi).elim
  intro s m; induction m generalizing s with
  | zero => intros; simp
  | succ m ih =>
    intro hsm hprev
    rcases (hstep s (by omega) hprev).eq_or_lt with heq | hlt
    · simp only [List.range'_succ, List.map_cons, heq]
      refine List.cons_le_cons (g s) (ih (s + 1) (by omega) fun i hi ↦ ?_)
      rcases lt_trichotomy i s with hlt' | rfl | _
      · exact hprev i hlt'
      · exact heq
      · omega
    · simp only [List.range'_succ, List.map_cons]; exact le_of_lt (List.Lex.rel hlt)

private theorem finrank_upperAnnihilating_congr {K C D : Type*} [Field K]
    [NonUnitalNonAssocRing C] [Module K C] [IsScalarTower K C C] [SMulCommClass K C C]
    [NonUnitalNonAssocRing D] [Module K D] [IsScalarTower K D D] [SMulCommClass K D D]
    (e : C ≃ₙₐ[K] D) (k : ℕ) :
    Module.finrank K (NonAssocAlgebra.upperAnnihilatingSeries K C k) =
      Module.finrank K (NonAssocAlgebra.upperAnnihilatingSeries K D k) := by
  rw [← NonAssocAlgebra.upperAnnihilatingSeries_map e k]
  exact (LinearEquiv.finrank_map_eq (NonAssocAlgebra.toLinearEquiv e) _).symm

/-- Exact rank–nullity decomposition $\dim_K \mathcal{B}^2(\mathcal{E}) + \dim_K \mathrm{Der}_K(A) =
\dim_K \{\varphi \in \mathrm{End}_K(A) \mid \delta_\mu \varphi \in \mathcal{Z}^2(V)\}$. -/
theorem finrank_coboundarySubmodule_add_finrank_derivation {ι K A : Type*} [Finite ι] [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis ι K A) :
    Module.finrank K (coboundarySubmodule b) +
        Module.finrank K (TauCeti.derivationLieAlgebra K A) =
      Module.finrank K (coboundaryCocycleDomain b) := by
  let _ : AddCommGroup (coboundaryCocycleDomain b) := Submodule.addCommGroup _
  let _ : Module K (coboundaryCocycleDomain b) := Submodule.module _
  let _ : AddCommGroup (cocycleSubmodule b) := Submodule.addCommGroup _
  let _ : Module K (cocycleSubmodule b) := Submodule.module _
  have : FiniteDimensional K A := Module.Finite.of_basis b
  let res : coboundaryCocycleDomain b →ₗ[K] cocycleSubmodule b :=
    { toFun := fun φ ↦ ⟨coboundaryMap K A φ.1, mem_coboundaryCocycleDomain_iff.mp φ.2⟩
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  have hrange : LinearMap.range res = coboundarySubmodule b := by
    ext ⟨θ, hθ⟩; simp only [LinearMap.mem_range, res, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [Subtype.mk.injEq, Subtype.exists, mem_coboundaryCocycleDomain_iff,
      mem_coboundarySubmodule_iff]
    exact ⟨fun ⟨φ, _, h⟩ ↦ ⟨φ, h⟩, fun ⟨φ, h⟩ ↦ ⟨φ, h.symm ▸ hθ, h⟩⟩
  let kerEquiv : LinearMap.ker res ≃ₗ[K] TauCeti.derivationLieAlgebra K A :=
    { toFun := fun φ ↦ ⟨φ.1.1, (mem_ker_coboundaryMap_iff φ.1.1).mp <|
        LinearMap.mem_ker.mpr (congrArg Subtype.val (LinearMap.mem_ker.mp φ.2))⟩
      invFun := fun D ↦ ⟨⟨D.1, by
        rw [mem_coboundaryCocycleDomain_iff,
          LinearMap.mem_ker.mp ((mem_ker_coboundaryMap_iff D.1).mpr D.2)]
        exact Submodule.zero_mem _⟩, LinearMap.mem_ker.mpr <| Subtype.ext <|
          LinearMap.mem_ker.mp ((mem_ker_coboundaryMap_iff D.1).mpr D.2)⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hrn := LinearMap.finrank_range_add_finrank_ker res
  rwa [hrange, kerEquiv.finrank_eq] at hrn

private theorem finrank_range_coboundaryMap_add_derivation {n : ℕ} {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis (Fin n) K A) :
    Module.finrank K (LinearMap.range (coboundaryMap K A)) +
      Module.finrank K (TauCeti.derivationLieAlgebra K A) = n * n := by
  classical
  have : FiniteDimensional K A := Module.Finite.of_basis b
  have hrn := LinearMap.finrank_range_add_finrank_ker (coboundaryMap K A)
  have hker : Module.finrank K (LinearMap.ker (coboundaryMap K A)) =
      Module.finrank K (TauCeti.derivationLieAlgebra K A) :=
    (LinearEquiv.ofEq _ (TauCeti.derivationLieAlgebra K A).toSubmodule
      (by ext φ; exact mem_ker_coboundaryMap_iff φ)).finrank_eq
  have hend : Module.finrank K (Module.End K A) = n * n := by
    rw [(LinearMap.toMatrix b b).finrank_eq, Module.finrank_matrix, Module.finrank_self, mul_one,
      Fintype.card_fin]
  omega

section Semicontinuity

variable {K A B : Type*} [RCLike K]
  [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
  [NonUnitalNonAssocRing B] [Module K B] [IsScalarTower K B B] [SMulCommClass K B B]

/-- Under `FormalDegeneration K A B`, $\dim_K \mathrm{ann}^k(A) \le \dim_K \mathrm{ann}^k(B)$ for
every $k \in \mathbb{N}$ (Proposition 5.7(i)–(ii)). -/
theorem finrank_upperAnnihilatingSeries_le_of_degeneration
    (hdeg : FormalDegeneration K A B) (k : ℕ) :
    Module.finrank K (NonAssocAlgebra.upperAnnihilatingSeries K A k) ≤
      Module.finrank K (NonAssocAlgebra.upperAnnihilatingSeries K B k) := by
  classical
  obtain ⟨n, bA, bB, hbA, hbB, hmdeg⟩ := (formalDegeneration_iff K A B).mp hdeg
  obtain ⟨g, _, hnat, htend⟩ := (matrixDegeneratesTo_iff _ _).mp hmdeg
  set M := structureMatrix bA; set L := structureMatrix bB
  rw [finrank_upperAnnihilating_congr (equivOfMatrix bA hbA),
    finrank_upperAnnihilating_congr (equivOfMatrix bB hbB)]
  have : (nhdsWithin (0 : ℝ) (Set.Ioc 0 1)).NeBot := nhdsWithin_Ioc_zero_neBot
  let S : ℝ → Fin (k + 1) → Finset (Fin n) := fun t j ↦ Finset.univ.filter fun i ↦
    stdBasis (basisChangeMatrix M (g t)) i ∈
      NonAssocAlgebra.upperAnnihilatingSeries K (OfMatrix (basisChangeMatrix M (g t))) j.val
  obtain ⟨T, hT⟩ := exists_frequently_of_finite
    (eventually_mem_nhdsWithin : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioc 0 1), t ∈ Set.Ioc 0 1) S
  obtain ⟨t₀, ht₀, hSt₀⟩ := hT.exists
  have hcard_M : Module.finrank K (NonAssocAlgebra.upperAnnihilatingSeries K (OfMatrix M) k) =
      (T (Fin.last k)).card := by
    rw [finrank_upperAnnihilating_congr (basisChangeAlgEquiv M (g t₀) (hnat t₀ ht₀)),
      finrank_upperAnnihilatingSeries (stdBasis _) (isNaturalBasis_stdBasis _) k,
      Nat.card_eq_fintype_card, ← hSt₀]
    simpa [S, Fin.last] using Fintype.card_coe (S t₀ (Fin.last k))
  have hind : ∀ m : ℕ, (hm : m ≤ k) → ∀ i ∈ T ⟨m, by omega⟩,
      stdBasis L i ∈ NonAssocAlgebra.upperAnnihilatingSeries K (OfMatrix L) m := by
    intro m hm; induction m with
    | zero =>
      intro i hi; rw [← hSt₀] at hi
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
        NonAssocAlgebra.upperAnnihilatingSeries_zero, Submodule.mem_bot] at hi
      exact ((stdBasis (basisChangeMatrix M (g t₀))).ne_zero i hi).elim
    | succ m ih =>
      intro i hi
      rw [mem_upperAnnihilatingSeries_succ_basis_iff (isNaturalBasis_stdBasis L),
        mul_self_eq_sum_structureMatrix (stdBasis L), structureMatrix_stdBasis]
      refine Submodule.sum_mem _ fun q _ ↦ ?_
      by_cases hq : q ∈ T ⟨m, by omega⟩
      · exact Submodule.smul_mem _ _ (ih (by omega) q hq)
      · have hzero : L i q = 0 := eq_of_tendsto_of_frequently_eq
          (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp htend i) q) (hT.mono fun t ⟨_, hSt⟩ ↦ by
            have hi_t : i ∈ S t ⟨m + 1, by omega⟩ := hSt ▸ hi
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi_t
            rw [mem_upperAnnihilatingSeries_succ_basis_iff
                (isNaturalBasis_stdBasis (basisChangeMatrix M (g t))),
              upperAnnihilatingSeries_eq_span (stdBasis (basisChangeMatrix M (g t)))
                (isNaturalBasis_stdBasis (basisChangeMatrix M (g t))) m,
              mem_span_image_iff_support_subset] at hi_t
            by_contra hne0
            exact hq (hSt ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ q, hi_t <| by
              rwa [Finset.mem_coe, mem_support_iff, ← structureMatrix_apply,
                structureMatrix_stdBasis]⟩))
        rw [hzero, zero_smul]; exact Submodule.zero_mem _
  rw [hcard_M, finrank_upperAnnihilatingSeries (stdBasis L) (isNaturalBasis_stdBasis L) k,
    Nat.card_eq_fintype_card]
  let target : Finset (Fin n) := Finset.univ.filter fun i ↦
    stdBasis L i ∈ NonAssocAlgebra.upperAnnihilatingSeries K (OfMatrix L) k
  exact (Finset.card_le_card fun i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hind k le_rfl i hi⟩).trans_eq
    (by simpa [target] using (Fintype.card_coe target).symm)

/-- **Proposition 5.7(i)**: under $A \to B$, $\dim_K \mathrm{ann}(A) \le \dim_K \mathrm{ann}(B)$. -/
theorem finrank_annihilator_le_of_degeneration (hdeg : FormalDegeneration K A B) :
    Module.finrank K (NonAssocAlgebra.annihilator K A) ≤
      Module.finrank K (NonAssocAlgebra.annihilator K B) := by
  rw [← NonAssocAlgebra.upperAnnihilatingSeries_one, ← NonAssocAlgebra.upperAnnihilatingSeries_one]
  exact finrank_upperAnnihilatingSeries_le_of_degeneration hdeg 1

/-- **Proposition 5.7(ii) (step increment)**: if $\dim_K \mathrm{ann}^k(A) =
\dim_K \mathrm{ann}^k(B)$ under $A \to B$, then
`annihilatingStep K A k ≤ annihilatingStep K B k`. -/
theorem annihilatingStep_le_of_degeneration (hdeg : FormalDegeneration K A B) {k : ℕ}
    (heq : Module.finrank K (NonAssocAlgebra.upperAnnihilatingSeries K A k) =
      Module.finrank K (NonAssocAlgebra.upperAnnihilatingSeries K B k)) :
    annihilatingStep K A k ≤ annihilatingStep K B k := by
  have hle := finrank_upperAnnihilatingSeries_le_of_degeneration hdeg (k + 1)
  rw [annihilatingStep_def, annihilatingStep_def, heq]; omega

private theorem finrank_upperAnnihilatingSeries_eq_sum {C : Type*}
    [NonUnitalNonAssocRing C] [Module K C] [IsScalarTower K C C] [SMulCommClass K C C]
    [FiniteDimensional K C] (k : ℕ) :
    Module.finrank K (NonAssocAlgebra.upperAnnihilatingSeries K C k) =
      ∑ i ∈ Finset.range k, annihilatingStep K C i := by
  induction k with
  | zero => rw [NonAssocAlgebra.upperAnnihilatingSeries_zero]; simp
  | succ k ih =>
    have hle := Submodule.finrank_mono (upperAnnihilatingSeries_mono K C (Nat.le_succ k))
    rw [Finset.sum_range_succ, ← ih, annihilatingStep_def, Nat.add_sub_cancel' hle]

/-- **Proposition 5.7(ii) (lexicographic order)**: under $A \to B$,
`annihilatingType K A r ≤ annihilatingType K B r` in the lexicographic order on `List ℕ`. -/
theorem annihilatingType_lex_le_of_degeneration (hdeg : FormalDegeneration K A B) (r : ℕ) :
    annihilatingType K A r ≤ annihilatingType K B r := by
  obtain ⟨_, bA, bB, _, _, _⟩ := (formalDegeneration_iff K A B).mp hdeg
  have : FiniteDimensional K A := Module.Finite.of_basis bA
  have : FiniteDimensional K B := Module.Finite.of_basis bB
  rw [annihilatingType_def, annihilatingType_def]
  refine list_map_range_le_of_step fun k _ hprev ↦ annihilatingStep_le_of_degeneration hdeg ?_
  rw [finrank_upperAnnihilatingSeries_eq_sum (K := K) (C := A) k,
    finrank_upperAnnihilatingSeries_eq_sum (K := K) (C := B) k]
  exact Finset.sum_congr rfl fun i hi ↦ hprev i (Finset.mem_range.mp hi)

/-- **Proposition 5.7(iii)**: under $A \to B$, $\dim_K B^2 \le \dim_K A^2$. -/
theorem finrank_squareSubmodule_le_of_degeneration (hdeg : FormalDegeneration K A B) :
    Module.finrank K (NonAssocAlgebra.squareSubmodule K B) ≤
      Module.finrank K (NonAssocAlgebra.squareSubmodule K A) := by
  obtain ⟨n, bA, bB, hbA, hbB, hmdeg⟩ := (formalDegeneration_iff K A B).mp hdeg
  obtain ⟨g, _, hnat, htend⟩ := (matrixDegeneratesTo_iff _ _).mp hmdeg
  set M := structureMatrix bA; set L := structureMatrix bB
  have hsq : ∀ N : Matrix (Fin n) (Fin n) K,
      Module.finrank K (NonAssocAlgebra.squareSubmodule K (OfMatrix N)) =
        Module.finrank K (Submodule.span K (Set.range fun i j : Fin n ↦ N i j)) := fun N ↦ by
    rw [squareSubmodule_eq_span_mul_self (stdBasis N) (isNaturalBasis_stdBasis N),
      ← LinearEquiv.finrank_map_eq (ofMatrixEquiv N), Submodule.map_span]
    refine congrArg (fun S : Set (Fin n → K) ↦ Module.finrank K (Submodule.span K S)) ?_
    ext v; simp only [Set.mem_image, Set.mem_range]
    exact ⟨fun ⟨_, ⟨i, rfl⟩, hv⟩ ↦ ⟨i, hv ▸ funext fun j ↦ (stdBasis_mul_self N i j).symm⟩,
      fun ⟨i, hv⟩ ↦ ⟨stdBasis N i * stdBasis N i, ⟨i, rfl⟩,
        hv ▸ funext fun j ↦ stdBasis_mul_self N i j⟩⟩
  have : (nhdsWithin (0 : ℝ) (Set.Ioc 0 1)).NeBot := nhdsWithin_Ioc_zero_neBot
  obtain ⟨t₀, ht₀, hle⟩ :=
    ((eventually_mem_nhdsWithin : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioc 0 1), t ∈ Set.Ioc 0 1).and <|
      finrank_span_le_of_tendsto
        (v := fun t (i j : Fin n) ↦ basisChangeMatrix M (g t) i j) (w := fun i j ↦ L i j)
        fun i j ↦ tendsto_pi_nhds.mp (tendsto_pi_nhds.mp htend i) j).exists
  rwa [finrank_squareSubmodule_congr (equivOfMatrix bB hbB), hsq L,
    finrank_squareSubmodule_congr (equivOfMatrix bA hbA),
    finrank_squareSubmodule_congr (basisChangeAlgEquiv M (g t₀) (hnat t₀ ht₀)),
    hsq (basisChangeMatrix M (g t₀))]

/-- Unconditional full-coboundary lower semicontinuity: under `FormalDegeneration K A B`,
$\dim_K \mathrm{im}(\delta_B) \le \dim_K \mathrm{im}(\delta_A)$. -/
theorem finrank_range_coboundaryMap_le_of_degeneration (hdeg : FormalDegeneration K A B) :
    Module.finrank K (LinearMap.range (coboundaryMap K B)) ≤
      Module.finrank K (LinearMap.range (coboundaryMap K A)) := by
  classical
  obtain ⟨n, bA, bB, hbA, hbB, hmdeg⟩ := (formalDegeneration_iff K A B).mp hdeg
  obtain ⟨g, _, hnat, htend⟩ := (matrixDegeneratesTo_iff _ _).mp hmdeg
  set M := structureMatrix bA; set L := structureMatrix bB
  let eEnd (N : Matrix (Fin n) (Fin n) K) :
      (Fin n × Fin n → K) ≃ₗ[K] Module.End K (OfMatrix N) :=
    ({ toFun := Function.curry
       invFun := Function.uncurry
       left_inv := Function.uncurry_curry
       right_inv := Function.curry_uncurry
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : (Fin n × Fin n → K) ≃ₗ[K] (Fin n → Fin n → K)).trans
      ((LinearEquiv.piCongrRight fun _ ↦ (ofMatrixEquiv N).symm).trans
        ((stdBasis N).constr K))
  let evalBilin (N : Matrix (Fin n) (Fin n) K) :
      (OfMatrix N →ₗ[K] OfMatrix N →ₗ[K] OfMatrix N) ≃ₗ[K] ((Fin n × Fin n × Fin n) → K) :=
    { toFun := fun θ u ↦ θ (stdBasis N u.1) (stdBasis N u.2.1) u.2.2
      invFun := fun f ↦ (stdBasis N).constr K fun i ↦ (stdBasis N).constr K fun j ↦
        (ofMatrixEquiv N).symm fun k ↦ f (i, j, k)
      left_inv := fun θ ↦ (stdBasis N).ext fun i ↦ (stdBasis N).ext fun j ↦ funext fun k ↦ by
        rw [Module.Basis.constr_basis, Module.Basis.constr_basis, ofMatrixEquiv_symm_apply]
      right_inv := fun f ↦ funext fun ⟨i, j, k⟩ ↦ by
        dsimp only
        rw [Module.Basis.constr_basis, Module.Basis.constr_basis, ofMatrixEquiv_symm_apply]
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hspan : ∀ N : Matrix (Fin n) (Fin n) K,
      Module.finrank K (LinearMap.range (coboundaryMap K (OfMatrix N))) =
        Module.finrank K (Submodule.span K (Set.range fun p : Fin n × Fin n ↦
          evalBilin N (coboundaryMap K (OfMatrix N) (eEnd N (Pi.single p 1))))) := fun N ↦ by
    have hcomp : Submodule.map (evalBilin N).toLinearMap
        (LinearMap.range (coboundaryMap K (OfMatrix N))) =
        Submodule.map (((evalBilin N).toLinearMap.comp (coboundaryMap K (OfMatrix N))).comp
          (eEnd N).toLinearMap) ⊤ := by
      rw [LinearMap.range_eq_map, ← LinearEquiv.range (eEnd N), LinearMap.range_eq_map,
        ← Submodule.map_comp, ← Submodule.map_comp]
    rw [← LinearEquiv.finrank_map_eq (evalBilin N), hcomp,
      ← (Pi.basisFun K (Fin n × Fin n)).span_eq, Submodule.map_span]
    refine congrArg (fun S ↦ Module.finrank K (Submodule.span K S)) ?_
    ext v
    simp only [Set.mem_image, Set.mem_range, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      Pi.basisFun_apply]
    exact ⟨fun ⟨_, ⟨p, rfl⟩, hv⟩ ↦ ⟨p, hv⟩, fun ⟨p, hv⟩ ↦ ⟨_, ⟨p, rfl⟩, hv⟩⟩
  have hcoord : ∀ (N : Matrix (Fin n) (Fin n) K) (f : Fin n × Fin n → K)
      (u : Fin n × Fin n × Fin n),
      evalBilin N (coboundaryMap K (OfMatrix N) (eEnd N f)) u =
        (if u.1 = u.2.1 then ∑ q : Fin n, N u.1 q * f (q, u.2.2) else 0) -
          f (u.2.1, u.1) * N u.1 u.2.2 - f (u.1, u.2.1) * N u.2.1 u.2.2 := by
    intro N f ⟨i, j, k⟩
    have he : ∀ q r : Fin n, eEnd N f (stdBasis N q) r = f (q, r) := fun q r ↦ by
      dsimp only [eEnd, LinearEquiv.trans_apply, LinearEquiv.coe_mk]
      rw [Module.Basis.constr_basis, LinearEquiv.piCongrRight_apply, ofMatrixEquiv_symm_apply]; rfl
    dsimp only
    change (coboundaryMap K (OfMatrix N) (eEnd N f) (stdBasis N i) (stdBasis N j)) k =
      (if i = j then ∑ q : Fin n, N i q * f (q, k) else 0) - f (j, i) * N i k - f (i, j) * N j k
    rw [coboundaryMap_apply, ofMatrix_sub_apply, ofMatrix_sub_apply, stdBasis_mul_coord,
      mul_comm (eEnd N f (stdBasis N i)) (stdBasis N j), stdBasis_mul_coord, he, he]
    congr 2
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      rw [mul_self_eq_sum_structureMatrix (stdBasis N), structureMatrix_stdBasis,
        map_sum, ofMatrix_sum_apply]
      exact Finset.sum_congr rfl fun q _ ↦ by rw [map_smul, ofMatrix_smul_apply, he]
    · rw [isNaturalBasis_stdBasis N i j hij, map_zero, ofMatrix_zero_apply]; simp [hij]
  have : (nhdsWithin (0 : ℝ) (Set.Ioc 0 1)).NeBot := nhdsWithin_Ioc_zero_neBot
  have hentry : ∀ a b : Fin n,
      Filter.Tendsto (fun t ↦ basisChangeMatrix M (g t) a b) (nhdsWithin 0 (Set.Ioc 0 1))
        (nhds (L a b)) := fun a b ↦ tendsto_pi_nhds.mp (tendsto_pi_nhds.mp htend a) b
  have htend_vec : ∀ (p : Fin n × Fin n) (u : Fin n × Fin n × Fin n),
      Filter.Tendsto (fun t ↦ evalBilin (basisChangeMatrix M (g t))
        (coboundaryMap K _ (eEnd _ (Pi.single p 1))) u) (nhdsWithin 0 (Set.Ioc 0 1))
        (nhds (evalBilin L (coboundaryMap K _ (eEnd L (Pi.single p 1))) u)) := fun p u ↦ by
    simp only [hcoord]
    refine ((?_ : Filter.Tendsto _ _ _).sub (tendsto_const_nhds.mul (hentry _ _))).sub
      (tendsto_const_nhds.mul (hentry _ _))
    split_ifs
    · suffices ∀ s : Finset (Fin n), Filter.Tendsto (fun t ↦ ∑ q ∈ s,
          basisChangeMatrix M (g t) u.1 q * (Pi.single p 1 : Fin n × Fin n → K) (q, u.2.2))
          (nhdsWithin 0 (Set.Ioc 0 1))
          (nhds (∑ q ∈ s, L u.1 q * (Pi.single p 1 : Fin n × Fin n → K) (q, u.2.2))) from
        this Finset.univ
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact ((hentry _ _).mul tendsto_const_nhds).add ih
    · exact tendsto_const_nhds
  obtain ⟨t₀, ht₀, hle⟩ :=
    ((eventually_mem_nhdsWithin : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioc 0 1), t ∈ Set.Ioc 0 1).and
      (finrank_span_le_of_tendsto htend_vec)).exists
  have hderA := (finrank_derivation_congr (equivOfMatrix bA hbA)).trans
    (finrank_derivation_congr (basisChangeAlgEquiv M (g t₀) (hnat t₀ ht₀)))
  have hderB := finrank_derivation_congr (equivOfMatrix bB hbB)
  have h1 := finrank_range_coboundaryMap_add_derivation bA
  have h2 := finrank_range_coboundaryMap_add_derivation bB
  have h3 := finrank_range_coboundaryMap_add_derivation (stdBasis (basisChangeMatrix M (g t₀)))
  have h4 := finrank_range_coboundaryMap_add_derivation (stdBasis L)
  dsimp only [M, L] at hderA hderB h3 h4
  rw [← hspan L, ← hspan (basisChangeMatrix M (g t₀))] at hle
  dsimp only [M, L] at hle; omega

/-- Upper semicontinuity of derivation dimension: $\dim_K \mathrm{Der}_K(A) \le
\dim_K \mathrm{Der}_K(B)$ under `FormalDegeneration K A B`. -/
theorem finrank_derivation_le_of_degeneration (hdeg : FormalDegeneration K A B) :
    Module.finrank K (TauCeti.derivationLieAlgebra K A) ≤
      Module.finrank K (TauCeti.derivationLieAlgebra K B) := by
  have hle := finrank_range_coboundaryMap_le_of_degeneration hdeg
  obtain ⟨_, bA, bB, _, _, _⟩ := (formalDegeneration_iff K A B).mp hdeg
  have := finrank_range_coboundaryMap_add_derivation bA
  have := finrank_range_coboundaryMap_add_derivation bB
  omega

/-- **Repaired Proposition 5.7(iv)**: if `structureMatrix bA` degenerates to `structureMatrix bB`
and $\dim_K \{\varphi \mid \delta_\lambda \varphi \in \mathcal{Z}^2\} \le
\dim_K \{\varphi \mid \delta_\mu \varphi \in \mathcal{Z}^2\}$, then
$\dim_K \mathcal{B}^2(B) \le \dim_K \mathcal{B}^2(A)$. -/
theorem finrank_coboundarySubmodule_le_of_matrixDegeneratesTo {n : ℕ}
    (bA : Module.Basis (Fin n) K A) (hbA : IsNaturalBasis bA)
    (bB : Module.Basis (Fin n) K B) (hbB : IsNaturalBasis bB)
    (hdeg : MatrixDegeneratesTo (structureMatrix bA) (structureMatrix bB))
    (hdom : Module.finrank K (coboundaryCocycleDomain bB) ≤
      Module.finrank K (coboundaryCocycleDomain bA)) :
    Module.finrank K (coboundarySubmodule bB) ≤ Module.finrank K (coboundarySubmodule bA) := by
  have := finrank_derivation_le_of_degeneration
    ((formalDegeneration_iff K A B).mpr ⟨n, bA, bB, hbA, hbB, hdeg⟩)
  have := finrank_coboundarySubmodule_add_finrank_derivation bA
  have := finrank_coboundarySubmodule_add_finrank_derivation bB
  omega

/-- **Repaired Proposition 5.7(v)**: under the hypotheses of
`finrank_coboundarySubmodule_le_of_matrixDegeneratesTo`,
$\dim_K \mathcal{H}^2(A) \le \dim_K \mathcal{H}^2(B)$. -/
theorem finrank_secondCohomology_le_of_matrixDegeneratesTo {n : ℕ}
    (bA : Module.Basis (Fin n) K A) (hbA : IsNaturalBasis bA)
    (bB : Module.Basis (Fin n) K B) (hbB : IsNaturalBasis bB)
    (hdeg : MatrixDegeneratesTo (structureMatrix bA) (structureMatrix bB))
    (hdom : Module.finrank K (coboundaryCocycleDomain bB) ≤
      Module.finrank K (coboundaryCocycleDomain bA)) :
    Module.finrank K (SecondCohomology bA) ≤ Module.finrank K (SecondCohomology bB) := by
  have := finrank_coboundarySubmodule_le_of_matrixDegeneratesTo bA hbA bB hbB hdeg hdom
  rw [finrank_secondCohomology bA, finrank_secondCohomology bB]; omega

end Semicontinuity

/-! #### Counterexample to literal Proposition 5.7(iv)–(v): $I_3 \to \mathrm{diag}(0, 1, 1)$ -/

/-- Source matrix $\mu = I_3$ for the counterexample to literal Proposition 5.7(iv)–(v). -/
def counterexampleMu : Matrix (Fin 3) (Fin 3) ℂ := 1

/-- Target matrix $\lambda = \mathrm{diag}(0, 1, 1)$ for the counterexample to Prop. 5.7(iv)–(v). -/
def counterexampleLam : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![0, (1 : ℂ), 1]

@[simp] private theorem counterexampleMu_apply (i j : Fin 3) :
    counterexampleMu i j = if i = j then 1 else 0 := by simp [counterexampleMu, Matrix.one_apply]

@[simp] private theorem counterexampleLam_apply (i j : Fin 3) :
    counterexampleLam i j = if i = j ∧ i ≠ 0 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [counterexampleLam]

/-- `counterexampleMu` matrix-degenerates to `counterexampleLam`. -/
theorem matrixDegeneratesTo_counterexample :
    MatrixDegeneratesTo counterexampleMu counterexampleLam :=
  (diagLaurent counterexampleMu counterexampleLam ![-1, 0, 0]
    (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)).matrixDegeneratesTo

/-- `OfMatrix counterexampleMu` formally degenerates to `OfMatrix counterexampleLam`. -/
theorem formalDegeneration_counterexample :
    FormalDegeneration ℂ (OfMatrix counterexampleMu) (OfMatrix counterexampleLam) :=
  matrixDegeneratesTo_counterexample.formalDegeneration

private theorem mem_coboundaryCocycleDomain_stdBasis_iff {n : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin n) (Fin n) K) (φ : Module.End K (OfMatrix M)) :
    φ ∈ coboundaryCocycleDomain (stdBasis M) ↔ ∀ i j k : Fin n, i ≠ j →
      φ (stdBasis M j) i * M i k + φ (stdBasis M i) j * M j k = 0 := by
  rw [mem_coboundaryCocycleDomain_iff, mem_cocycleSubmodule_iff]
  refine ⟨fun h i j k hij ↦ ?_, fun h i j hij ↦ funext fun k ↦ ?_⟩
  · have hk := congrFun (h i j hij) k
    rw [coboundaryMap_apply, isNaturalBasis_stdBasis M i j hij, map_zero, zero_sub,
      ofMatrix_sub_apply, ofMatrix_neg_apply, ofMatrix_zero_apply, stdBasis_mul_coord,
      mul_comm (φ (stdBasis M i)) (stdBasis M j), stdBasis_mul_coord] at hk
    linear_combination -hk
  · rw [coboundaryMap_apply, isNaturalBasis_stdBasis M i j hij, map_zero, zero_sub,
      ofMatrix_sub_apply, ofMatrix_neg_apply, ofMatrix_zero_apply, stdBasis_mul_coord,
      mul_comm (φ (stdBasis M i)) (stdBasis M j), stdBasis_mul_coord]
    linear_combination -h i j k hij

private theorem finrank_submodule_end_eq_card {n : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin n) (Fin n) K) (S : Submodule K (Module.End K (OfMatrix M)))
    (P : Fin n × Fin n → Prop) [DecidablePred P]
    (hS : ∀ φ : Module.End K (OfMatrix M), φ ∈ S ↔ ∀ j i : Fin n, ¬ P (j, i) →
      φ (stdBasis M j) i = 0) :
    Module.finrank K S = Fintype.card {p : Fin n × Fin n // P p} := by
  let b := stdBasis M
  let T := S.map (LinearMap.toMatrix b b).toLinearMap
  let e : T ≃ₗ[K] ({p : Fin n × Fin n // P p} → K) :=
    { toFun := fun A p ↦ A.1 p.1.2 p.1.1
      invFun := fun f ↦ ⟨Matrix.of fun i j ↦ if h : P (j, i) then f ⟨(j, i), h⟩ else 0, by
        rw [Submodule.mem_map]
        let A : Matrix (Fin n) (Fin n) K :=
          Matrix.of fun a c ↦ if hp : P (c, a) then f ⟨(c, a), hp⟩ else 0
        refine ⟨(LinearMap.toMatrix b b).symm A, (hS _).mpr fun j i hnp ↦ ?_,
          LinearEquiv.apply_symm_apply _ _⟩
        have h : (((LinearMap.toMatrix b b).symm A) (stdBasis M j)) i = A i j := calc
          (((LinearMap.toMatrix b b).symm A) (stdBasis M j)) i
            = b.repr (((LinearMap.toMatrix b b).symm A) (b j)) i := (stdBasis_repr_apply M _ i).symm
          _ = LinearMap.toMatrix b b ((LinearMap.toMatrix b b).symm A) i j :=
              (LinearMap.toMatrix_apply b b _ i j).symm
          _ = A i j := congrArg (fun N : Matrix (Fin n) (Fin n) K ↦ N i j)
              (LinearEquiv.apply_symm_apply (LinearMap.toMatrix b b) A)
        simpa [A, hnp] using h⟩
      left_inv := fun ⟨A, hA⟩ ↦ Subtype.ext <| Matrix.ext fun i j ↦ by
        obtain ⟨φ, hφS, rfl⟩ := Submodule.mem_map.mp hA
        simp only [Matrix.of_apply, LinearEquiv.coe_coe]
        by_cases hp : P (j, i)
        · simp [hp]
        · simp [hp, LinearMap.toMatrix_apply, b, (hS φ).mp hφS j i hp]
      right_inv := fun f ↦ funext fun ⟨⟨j, i⟩, hp⟩ ↦ by simp [hp]
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [← LinearEquiv.finrank_map_eq (LinearMap.toMatrix b b) S, e.finrank_eq, Module.finrank_pi]

/-- $\dim_{\mathbb{C}} \mathcal{B}^2(\mu) = 3$ for $\mu = I_3$. -/
theorem finrank_coboundarySubmodule_counterexampleMu :
    Module.finrank ℂ (coboundarySubmodule (stdBasis counterexampleMu)) = 3 := by
  have hperf : NonAssocAlgebra.IsPerfect ℂ (OfMatrix counterexampleMu) := by
    rw [isPerfect_ofMatrix_iff_det_ne_zero, counterexampleMu, Matrix.det_one]; exact one_ne_zero
  have : Subsingleton (TauCeti.derivationLieAlgebra ℂ (OfMatrix counterexampleMu)) :=
    subsingleton_derivationLieAlgebra_of_isPerfect_charZero (stdBasis counterexampleMu)
      (isNaturalBasis_stdBasis counterexampleMu) hperf
  have hdom : Module.finrank ℂ (coboundaryCocycleDomain (stdBasis counterexampleMu)) =
      Fintype.card {p : Fin 3 × Fin 3 // p.1 = p.2} :=
    finrank_submodule_end_eq_card counterexampleMu _ (fun p ↦ p.1 = p.2) fun φ ↦ by
      rw [mem_coboundaryCocycleDomain_stdBasis_iff]
      refine ⟨fun h j i hne ↦ by
        have hji : i ≠ j := Ne.symm hne
        simpa [hne, hji] using h i j i hji, fun h i j k hij ↦ ?_⟩
      simp [h j i hij.symm, h i j hij]
  have h0 : Module.finrank ℂ (TauCeti.derivationLieAlgebra ℂ (OfMatrix counterexampleMu)) = 0 :=
    Module.finrank_zero_of_subsingleton
  have hsum := finrank_coboundarySubmodule_add_finrank_derivation (stdBasis counterexampleMu)
  have hcard : Fintype.card {p : Fin 3 × Fin 3 // p.1 = p.2} = 3 := by decide
  rw [h0, add_zero, hdom, hcard] at hsum; exact hsum

/-- $\dim_{\mathbb{C}} \mathcal{B}^2(\lambda) = 4$ for $\lambda = \mathrm{diag}(0, 1, 1)$. -/
theorem finrank_coboundarySubmodule_counterexampleLam :
    Module.finrank ℂ (coboundarySubmodule (stdBasis counterexampleLam)) = 4 := by
  let b := stdBasis counterexampleLam
  let Pdom : Fin 3 × Fin 3 → Prop := fun p ↦ (p.1 = 0 → p.2 = 0) ∧ (p.1 ≠ 0 → p.2 = 0 ∨ p.2 = p.1)
  have hdom : Module.finrank ℂ (coboundaryCocycleDomain b) = Fintype.card {p // Pdom p} :=
    finrank_submodule_end_eq_card counterexampleLam _ Pdom fun φ ↦ by
      rw [mem_coboundaryCocycleDomain_stdBasis_iff]
      refine ⟨fun h j i hnp ↦ ?_, fun h i j k hij ↦ ?_⟩
      · have h01 : φ (b 0) 1 = 0 := by simpa [b] using h 0 1 1 (by decide)
        have h02 : φ (b 0) 2 = 0 := by simpa [b] using h 0 2 2 (by decide)
        have h12 : φ (b 1) 2 = 0 := by simpa [b] using h 1 2 2 (by decide)
        have h21 : φ (b 2) 1 = 0 := by simpa [b] using h 1 2 1 (by decide)
        fin_cases j <;> fin_cases i <;> simp_all [Pdom, b]
      · fin_cases i <;> fin_cases j <;> fin_cases k <;>
          simp_all [Pdom, h 0 1 (by decide), h 0 2 (by decide), h 1 2 (by decide),
            h 2 1 (by decide)]
  have hder : Module.finrank ℂ (TauCeti.derivationLieAlgebra ℂ (OfMatrix counterexampleLam)) =
      Fintype.card {p : Fin 3 × Fin 3 // p = (0, 0)} :=
    finrank_submodule_end_eq_card counterexampleLam
      (TauCeti.derivationLieAlgebra ℂ (OfMatrix counterexampleLam)).toSubmodule (· = (0, 0))
      fun D ↦ by
        change D ∈ TauCeti.derivationLieAlgebra ℂ _ ↔ _
        rw [mem_derivationLieAlgebra_iff_repr b (isNaturalBasis_stdBasis counterexampleLam) D]
        simp only [b, stdBasis_repr_apply, structureMatrix_stdBasis]
        refine ⟨fun ⟨hoff, hdiag⟩ j i hne ↦ ?_, fun hD ↦ ⟨fun i j k hij ↦ ?_, fun i k ↦ ?_⟩⟩
        · have h01 : D (b 0) 1 = 0 := by simpa [b] using hoff 0 1 1 (by decide)
          have h02 : D (b 0) 2 = 0 := by simpa [b] using hoff 0 2 2 (by decide)
          have h1 : ∀ k : Fin 3, D (b 1) k = 0 := fun k ↦ by
            have hk := hdiag 1 k
            simp only [Fin.sum_univ_three, counterexampleLam_apply, Fin.isValue, ne_eq] at hk
            fin_cases k
            · simpa [b] using hk
            · have hk' : D (stdBasis counterexampleLam 1) 1 =
                  2 * D (stdBasis counterexampleLam 1) 1 := by simpa using hk
              change D (stdBasis counterexampleLam 1) 1 = 0; linear_combination -hk'
            · simpa [b] using hk
          have h2 : ∀ k : Fin 3, D (b 2) k = 0 := fun k ↦ by
            have hk := hdiag 2 k
            simp only [Fin.sum_univ_three, counterexampleLam_apply, Fin.isValue, ne_eq] at hk
            fin_cases k
            · simpa [b] using hk
            · simpa [b] using hk
            · have hk' : D (stdBasis counterexampleLam 2) 2 =
                  2 * D (stdBasis counterexampleLam 2) 2 := by simpa using hk
              change D (stdBasis counterexampleLam 2) 2 = 0; linear_combination -hk'
          fin_cases j <;> fin_cases i <;> simp_all [b]
        · fin_cases i <;> fin_cases j <;> fin_cases k <;>
            simp_all [hD 0 1 (by decide), hD 0 2 (by decide), hD 1 2 (by decide),
              hD 2 1 (by decide)]
        · simp only [Fin.sum_univ_three]; fin_cases i <;> fin_cases k <;>
            simp [hD 1 0 (by decide), hD 1 1 (by decide), hD 1 2 (by decide),
              hD 2 0 (by decide), hD 2 1 (by decide), hD 2 2 (by decide)]
  have hsum := finrank_coboundarySubmodule_add_finrank_derivation b
  have hc1 : Fintype.card {p // Pdom p} = 5 := by decide
  have hc2 : Fintype.card {p : Fin 3 × Fin 3 // p = (0, 0)} = 1 := by decide
  rw [hdom, hc1, hder, hc2] at hsum; dsimp only [b] at hsum; omega

/-- $\dim_{\mathbb{C}} \mathcal{H}^2(\mu) = 6$ for $\mu = I_3$. -/
theorem finrank_secondCohomology_counterexampleMu :
    Module.finrank ℂ (SecondCohomology (stdBasis counterexampleMu)) = 6 := by
  rw [finrank_secondCohomology, Fintype.card_fin, finrank_coboundarySubmodule_counterexampleMu]
  norm_num

/-- $\dim_{\mathbb{C}} \mathcal{H}^2(\lambda) = 5$ for $\lambda = \mathrm{diag}(0, 1, 1)$. -/
theorem finrank_secondCohomology_counterexampleLam :
    Module.finrank ℂ (SecondCohomology (stdBasis counterexampleLam)) = 5 := by
  rw [finrank_secondCohomology, Fintype.card_fin, finrank_coboundarySubmodule_counterexampleLam]
  norm_num

/-- Counterexample refuting literal Proposition 5.7(iv) and (v): $\mu = I_3 \to
\lambda = \mathrm{diag}(0, 1, 1)$, yet $\dim_{\mathbb{C}} \mathcal{B}^2(\mu) <
\dim_{\mathbb{C}} \mathcal{B}^2(\lambda)$ and $\dim_{\mathbb{C}} \mathcal{H}^2(\lambda) <
\dim_{\mathbb{C}} \mathcal{H}^2(\mu)$. -/
theorem counterexample_prop5_7_iv_v :
    FormalDegeneration ℂ (OfMatrix counterexampleMu) (OfMatrix counterexampleLam) ∧
      Module.finrank ℂ (coboundarySubmodule (stdBasis counterexampleMu)) <
        Module.finrank ℂ (coboundarySubmodule (stdBasis counterexampleLam)) ∧
      Module.finrank ℂ (SecondCohomology (stdBasis counterexampleLam)) <
        Module.finrank ℂ (SecondCohomology (stdBasis counterexampleMu)) := by
  refine ⟨formalDegeneration_counterexample, ?_, ?_⟩
  · rw [finrank_coboundarySubmodule_counterexampleMu, finrank_coboundarySubmodule_counterexampleLam]
    omega
  · rw [finrank_secondCohomology_counterexampleLam, finrank_secondCohomology_counterexampleMu]
    omega

/-- Literal Proposition 5.7(iv) is false in general: `MatrixDegeneratesTo M L` does not imply
$\dim_{\mathbb{C}} \mathcal{B}^2(L) \le \dim_{\mathbb{C}} \mathcal{B}^2(M)$. -/
theorem not_forall_finrank_coboundarySubmodule_antitone :
    ¬ ∀ (n : ℕ) (M L : Matrix (Fin n) (Fin n) ℂ), MatrixDegeneratesTo M L →
      Module.finrank ℂ (coboundarySubmodule (stdBasis L)) ≤
        Module.finrank ℂ (coboundarySubmodule (stdBasis M)) := fun h ↦ by
  have hle := h 3 counterexampleMu counterexampleLam matrixDegeneratesTo_counterexample
  rw [finrank_coboundarySubmodule_counterexampleLam,
    finrank_coboundarySubmodule_counterexampleMu] at hle
  omega

/-- Literal Proposition 5.7(v) is false in general: `MatrixDegeneratesTo M L` does not imply
$\dim_{\mathbb{C}} \mathcal{H}^2(M) \le \dim_{\mathbb{C}} \mathcal{H}^2(L)$. -/
theorem not_forall_finrank_secondCohomology_mono :
    ¬ ∀ (n : ℕ) (M L : Matrix (Fin n) (Fin n) ℂ), MatrixDegeneratesTo M L →
      Module.finrank ℂ (SecondCohomology (stdBasis M)) ≤
        Module.finrank ℂ (SecondCohomology (stdBasis L)) := fun h ↦ by
  have hle := h 3 counterexampleMu counterexampleLam matrixDegeneratesTo_counterexample
  rw [finrank_secondCohomology_counterexampleMu,
    finrank_secondCohomology_counterexampleLam] at hle
  omega

/-- Concrete non-degenerate witness for the repaired Proposition 5.7(iv)–(v) bounds
(`finrank_coboundarySubmodule_le_of_matrixDegeneratesTo` and
`finrank_secondCohomology_le_of_matrixDegeneratesTo`): `matE2 ℂ` degenerates to `matE1 ℂ` with
matching cocycle-domain dimension $3 \le 3$, $\dim \mathcal{B}^2(\mathcal{E}_1) = 2 \le 3 =
\dim \mathcal{B}^2(\mathcal{E}_2)$, and $\dim \mathcal{H}^2(\mathcal{E}_2) = 1 \le 2 =
\dim \mathcal{H}^2(\mathcal{E}_1)$. -/
theorem matE2ToMatE1_degeneration_and_dom :
    MatrixDegeneratesTo (matE2 ℂ) (matE1 ℂ) ∧
      Module.finrank ℂ (coboundaryCocycleDomain (stdBasis (matE1 ℂ))) = 3 ∧
      Module.finrank ℂ (coboundaryCocycleDomain (stdBasis (matE2 ℂ))) = 3 ∧
      Module.finrank ℂ (coboundarySubmodule (stdBasis (matE1 ℂ))) = 2 ∧
      Module.finrank ℂ (coboundarySubmodule (stdBasis (matE2 ℂ))) = 3 ∧
      Module.finrank ℂ (SecondCohomology (stdBasis (matE2 ℂ))) = 1 ∧
      Module.finrank ℂ (SecondCohomology (stdBasis (matE1 ℂ))) = 2 := by
  let b1 := stdBasis (matE1 ℂ)
  let b2 := stdBasis (matE2 ℂ)
  have hdeg : MatrixDegeneratesTo (matE2 ℂ) (matE1 ℂ) :=
    (diagLaurent (matE2 ℂ) (matE1 ℂ) ![0, -1]
      (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all)
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)).matrixDegeneratesTo
  have hdom1 : Module.finrank ℂ (coboundaryCocycleDomain b1) = 3 := by
    have hcard : Fintype.card {p : Fin 2 × Fin 2 // p ≠ (1, 0)} = 3 := by decide
    rw [← hcard]
    refine finrank_submodule_end_eq_card (matE1 ℂ) _ (· ≠ (1, 0)) fun φ ↦ ?_
    rw [mem_coboundaryCocycleDomain_stdBasis_iff]
    refine ⟨fun h j i hne ↦ ?_, fun h i j k hij ↦ ?_⟩
    · have hji : (j, i) = (1, 0) := by simpa using hne
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hji
      simpa [b1] using h 0 1 0 (by decide)
    · fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [h 1 0 (by simp)]
  have hdom2 : Module.finrank ℂ (coboundaryCocycleDomain b2) = 3 := by
    let L : Module.End ℂ (OfMatrix (matE2 ℂ)) →ₗ[ℂ] ℂ :=
      { toFun := fun φ ↦ φ (b2 1) 0 + φ (b2 0) 1
        map_add' := fun φ ψ ↦ by simp only [LinearMap.add_apply, ofMatrix_add_apply]; ring
        map_smul' := fun c φ ↦ by
          simp only [LinearMap.smul_apply, ofMatrix_smul_apply, smul_eq_mul, RingHom.id_apply]
          ring }
    have hker : LinearMap.ker L = coboundaryCocycleDomain b2 := by
      ext φ
      rw [LinearMap.mem_ker, mem_coboundaryCocycleDomain_stdBasis_iff]
      refine ⟨fun h i j k hij ↦ ?_, fun h ↦ by simpa [b2, L] using h 0 1 0 (by decide)⟩
      have hL : φ (b2 1) 0 + φ (b2 0) 1 = 0 := h
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [b2, add_comm]
    have hrange : LinearMap.range L = ⊤ := by
      rw [eq_top_iff]; intro c _
      let φ : Module.End ℂ (OfMatrix (matE2 ℂ)) :=
        { toFun := fun x ↦ (c * x 1) • b2 0
          map_add' := fun x y ↦ by rw [ofMatrix_add_apply, mul_add, add_smul]
          map_smul' := fun r x ↦ funext fun k ↦ by
            simp only [ofMatrix_smul_apply, RingHom.id_apply]; ring }
      refine ⟨φ, ?_⟩
      change ((c * (b2 1) 1) • b2 0) 0 + ((c * (b2 0) 1) • b2 0) 1 = c
      simp [b2, ofMatrix_smul_apply]
    have hend : Module.finrank ℂ (Module.End ℂ (OfMatrix (matE2 ℂ))) = 4 := by
      rw [(LinearMap.toMatrix b2 b2).finrank_eq, Module.finrank_matrix, Module.finrank_self,
        mul_one, Fintype.card_fin]
    have : Module.Finite ℂ (Module.End ℂ (OfMatrix (matE2 ℂ))) :=
      Module.Finite.equiv (LinearMap.toMatrix b2 b2).symm
    have hsum := LinearMap.finrank_range_add_finrank_ker L
    rw [hrange, finrank_top, Module.finrank_self, hker, hend] at hsum
    omega
  have hder1 : Module.finrank ℂ (TauCeti.derivationLieAlgebra ℂ (OfMatrix (matE1 ℂ))) = 1 := by
    have hcard : Fintype.card {p : Fin 2 × Fin 2 // p = (1, 1)} = 1 := by decide
    rw [← hcard]
    refine finrank_submodule_end_eq_card (matE1 ℂ)
      (TauCeti.derivationLieAlgebra ℂ (OfMatrix (matE1 ℂ))).toSubmodule (· = (1, 1)) fun D ↦ ?_
    change D ∈ TauCeti.derivationLieAlgebra ℂ _ ↔ _
    rw [mem_derivationLieAlgebra_iff_repr b1 (isNaturalBasis_stdBasis (matE1 ℂ)) D]
    simp only [b1, stdBasis_repr_apply, structureMatrix_stdBasis]
    refine ⟨fun ⟨hoff, hdiag⟩ j i hne ↦ ?_, fun hD ↦ ⟨fun i j k hij ↦ ?_, fun i k ↦ ?_⟩⟩
    · have h10 : D (b1 1) 0 = 0 := by simpa [b1] using hoff 0 1 0 (by decide)
      have h00 : D (b1 0) 0 = 0 := by
        have hk := hdiag 0 0
        simp only [Fin.sum_univ_two, matE1_apply, Fin.isValue, and_self, ↓reduceIte, one_mul,
          one_ne_zero, and_false, zero_mul, add_zero] at hk
        have hk' : D (b1 0) 0 = 2 * D (b1 0) 0 := by simpa [b1] using hk
        linear_combination -hk'
      have h01 : D (b1 0) 1 = 0 := by
        have hk := hdiag 0 1
        simp only [Fin.sum_univ_two, matE1_apply, Fin.isValue] at hk
        simpa [b1] using hk
      fin_cases j <;> fin_cases i <;> simp_all [b1]
    · fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [hD 1 0 (by simp)]
    · simp only [Fin.sum_univ_two]
      fin_cases i <;> fin_cases k <;>
        simp [hD 0 0 (by simp), hD 0 1 (by simp), hD 1 0 (by simp)]
  have hder2 : Module.finrank ℂ (TauCeti.derivationLieAlgebra ℂ (OfMatrix (matE2 ℂ))) = 0 := by
    have hcard : Fintype.card {p : Fin 2 × Fin 2 // False} = 0 := by decide
    rw [← hcard]
    refine finrank_submodule_end_eq_card (matE2 ℂ)
      (TauCeti.derivationLieAlgebra ℂ (OfMatrix (matE2 ℂ))).toSubmodule (fun _ ↦ False) fun D ↦ ?_
    change D ∈ TauCeti.derivationLieAlgebra ℂ _ ↔ _
    rw [mem_derivationLieAlgebra_iff_repr b2 (isNaturalBasis_stdBasis (matE2 ℂ)) D]
    simp only [b2, stdBasis_repr_apply, structureMatrix_stdBasis]
    refine ⟨fun ⟨hoff, hdiag⟩ j i _ ↦ ?_, fun hD ↦ ⟨fun i j k hij ↦ ?_, fun i k ↦ ?_⟩⟩
    · have h00 : D (b2 0) 0 = 0 := by
        have hk := hdiag 0 0
        simp only [Fin.sum_univ_two, matE2_apply, Fin.isValue, ↓reduceIte, one_mul] at hk
        have hk' : D (b2 0) 0 = 2 * D (b2 0) 0 := by simpa [b2] using hk
        linear_combination -hk'
      have h01 : D (b2 0) 1 = 0 := by
        have hk := hdiag 0 1
        simp only [Fin.sum_univ_two, matE2_apply, Fin.isValue, one_ne_zero, ↓reduceIte,
          zero_mul, add_zero] at hk
        simpa [b2] using hk
      have h10 : D (b2 1) 0 = 0 := by
        have hk := hoff 0 1 0 (by decide)
        simpa [b2, h01] using hk
      have h11 : D (b2 1) 1 = 0 := by
        have hk := hdiag 1 0
        simp only [Fin.sum_univ_two, matE2_apply, Fin.isValue, ↓reduceIte, one_mul] at hk
        have hk' : D (b2 0) 0 = 2 * D (b2 1) 1 := by simpa [b2] using hk
        rw [h00] at hk'; linear_combination -hk' / 2
      fin_cases j <;> fin_cases i <;> simp [b2, h00, h01, h10, h11]
    · fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp_all [hD 0 1 id, hD 1 0 id]
    · simp only [Fin.sum_univ_two]
      fin_cases i <;> fin_cases k <;>
        simp [hD 0 0 False.elim, hD 0 1 False.elim, hD 1 0 False.elim, hD 1 1 False.elim]
  have hcob1 : Module.finrank ℂ (coboundarySubmodule b1) = 2 := by
    have hsum := finrank_coboundarySubmodule_add_finrank_derivation b1
    rw [hdom1, hder1] at hsum; omega
  have hcob2 : Module.finrank ℂ (coboundarySubmodule b2) = 3 := by
    have hsum := finrank_coboundarySubmodule_add_finrank_derivation b2
    rw [hdom2, hder2] at hsum; omega
  have hcoh2 : Module.finrank ℂ (SecondCohomology b2) = 1 := by
    have hsum := finrank_secondCohomology b2
    rw [hcob2, Fintype.card_fin] at hsum; omega
  have hcoh1 : Module.finrank ℂ (SecondCohomology b1) = 2 := by
    have hsum := finrank_secondCohomology b1
    rw [hcob1, Fintype.card_fin] at hsum; omega
  exact ⟨hdeg, hdom1, hdom2, hcob1, hcob2, hcoh2, hcoh1⟩

end DegenerationInvariants

/-! ### 3. Non-transitivity of formal degenerations (Example 5.8 & Remark 5.9) -/

section NonTransitivity

/-- First degeneration $\mu_1 \to \mu_2$ in Example 5.8 (`1 → matE1 ℂ`). -/
theorem example5_8_mu1_degeneratesTo_mu2 :
    MatrixDegeneratesTo (1 : Matrix (Fin 2) (Fin 2) ℂ) (matE1 ℂ) :=
  (diagLaurent 1 (matE1 ℂ) ![0, -1]
    (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)).matrixDegeneratesTo

/-- Invertible family $h_t = \begin{pmatrix} t^{-1} & 0 \\ t^{-2} & t^{-1} \end{pmatrix}$ in
Example 5.8 (extended by $1$ at $t = 0$). -/
noncomputable def example5_8H (t : ℝ) : GL (Fin 2) ℂ :=
  if ht : t = 0 then 1 else
    let c : ℂ := algebraMap ℝ ℂ t
    have hc : c ≠ 0 := (map_ne_zero (algebraMap ℝ ℂ)).mpr ht
    { val := Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then c⁻¹ else 0) else (if j = 0 then c⁻¹ * c⁻¹ else c⁻¹)
      inv := Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then c else 0) else (if j = 0 then -1 else c)
      val_inv := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hc]
      inv_val := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hc] }

@[simp] private theorem example5_8H_inv_apply {t : ℝ} (ht : t ≠ 0) (i j : Fin 2) :
    (↑((example5_8H t)⁻¹) : Matrix (Fin 2) (Fin 2) ℂ) i j =
      if i = 0 then (if j = 0 then algebraMap ℝ ℂ t else 0)
      else (if j = 0 then -1 else algebraMap ℝ ℂ t) := by simp [example5_8H, ht]

/-- Second degeneration $\mu_2 \to \mu_3$ in Example 5.8 (`matE1 ℂ → mu2_2 ℂ`). -/
theorem example5_8_mu2_degeneratesTo_mu3 : MatrixDegeneratesTo (matE1 ℂ) (mu2_2 ℂ) :=
  ({ g := example5_8H
     coeff := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 0 else 1
     exp := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then -2 else -1
     entry_eq := fun t ht i j ↦ by
       fin_cases i <;> fin_cases j <;>
         simp [example5_8H, ht.1.ne', show (-2 : ℤ) = Int.negSucc 1 from rfl, sq]
     natural := fun t ht ↦ by
       rw [isNaturalBasisChange_iff]; intro i j hij m
       fin_cases i <;> fin_cases j <;> fin_cases m <;> simp [ht.1.ne', Fin.sum_univ_two] at hij ⊢
     poly := Matrix.of fun i j ↦ if i = 0 then (if j = 0 then Polynomial.X else 1) else 0
     basisChange_eq_eval := fun t ht i j ↦ by
       have hc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
       have h01 : (t : ℂ)⁻¹ * (t : ℂ)⁻¹ * ((t : ℂ) * (t : ℂ)) = 1 := calc
         (t : ℂ)⁻¹ * (t : ℂ)⁻¹ * ((t : ℂ) * (t : ℂ))
           = ((t : ℂ)⁻¹ * t) * ((t : ℂ)⁻¹ * t) := by ring
         _ = 1 := by simp [hc]
       fin_cases i <;> fin_cases j <;>
         simp [basisChangeMatrix_apply, example5_8H, Fin.sum_univ_two, ht.1.ne', h01]
     coeff_zero := fun i j ↦ by
       fin_cases i <;> fin_cases j <;> simp } :
    LaurentBasisChange (matE1 ℂ) (mu2_2 ℂ)).matrixDegeneratesTo

private theorem basisChangeMatrix_offDiag_eq_zero_of_diag_fin2 {d : Fin 2 → ℂ}
    (hd : ∀ k : Fin 2, d k ≠ 0) {g : GL (Fin 2) ℂ}
    (hg : IsNaturalBasisChange (Matrix.diagonal d) g) {i j : Fin 2} (hij : i ≠ j) :
    basisChangeMatrix (Matrix.diagonal d) g i j = 0 := by
  rw [isNaturalBasisChange_iff] at hg
  let Q : Matrix (Fin 2) (Fin 2) ℂ := ↑(g⁻¹); let P : Matrix (Fin 2) (Fin 2) ℂ := ↑g
  have horth : ∀ k : Fin 2, Q k i * Q k j = 0 := fun k ↦ by
    have hk := hg i j hij k
    rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [Matrix.diagonal_apply_ne _ hlk])
      (fun hk' ↦ (hk' (Finset.mem_univ k)).elim), Matrix.diagonal_apply_eq] at hk
    exact (mul_eq_zero.mp hk).resolve_left (hd k)
  have hcol : Q 0 i = 0 ∨ Q 1 i = 0 := by
    by_contra hnot; push Not at hnot
    have h0j : Q 0 j = 0 := (mul_eq_zero.mp (horth 0)).resolve_left hnot.1
    have h1j : Q 1 j = 0 := (mul_eq_zero.mp (horth 1)).resolve_left hnot.2
    have hjj : (P * Q) j j = (1 : Matrix (Fin 2) (Fin 2) ℂ) j j :=
      congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ ↦ N j j) (Units.mul_inv g)
    rw [Matrix.mul_apply, Fin.sum_univ_two, h0j, h1j, Matrix.one_apply_eq] at hjj
    norm_num at hjj
  have hpq : P j 0 * Q 0 i + P j 1 * Q 1 i = 0 := by
    have hji : (P * Q) j i = (1 : Matrix (Fin 2) (Fin 2) ℂ) j i :=
      congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ ↦ N j i) (Units.mul_inv g)
    rwa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_ne hij.symm] at hji
  rw [basisChangeMatrix_apply, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, Matrix.diagonal_apply, Fin.isValue, ↓reduceIte, zero_ne_one,
    one_ne_zero, mul_zero, zero_mul, add_zero, zero_add]
  change P j 0 * d 0 * (Q 0 i * Q 0 i) + P j 1 * d 1 * (Q 1 i * Q 1 i) = 0
  rcases hcol with h0 | h1
  · rw [h0] at hpq ⊢; linear_combination d 1 * Q 1 i * hpq
  · rw [h1] at hpq ⊢; linear_combination d 0 * Q 0 i * hpq

/-- **Example 5.8 ($\mu_1 \not\to \mu_3$)**: $\mu_1 = I_2$ does not formally degenerate to
$\mu_3 = \mu_{2,2}$ relative to any choice of natural bases. -/
theorem example5_8_not_formalDegeneration_mu1_mu3 :
    ¬ FormalDegeneration ℂ (OfMatrix (1 : Matrix (Fin 2) (Fin 2) ℂ)) (OfMatrix (mu2_2 ℂ)) := by
  intro hdeg
  obtain ⟨n, bA, bB, hbA, hbB, hmdeg⟩ := (formalDegeneration_iff _ _ _).mp hdeg
  obtain ⟨g, _, hnat, htend⟩ := (matrixDegeneratesTo_iff _ _).mp hmdeg
  have hn : n = 2 := by
    have h1 := Module.finrank_eq_card_basis bA
    rw [finrank_ofMatrix, Fintype.card_fin, Fintype.card_fin] at h1; exact h1.symm
  subst hn
  have hperf : NonAssocAlgebra.IsPerfect ℂ (OfMatrix (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [isPerfect_ofMatrix_iff_det_ne_zero, Matrix.det_one]; exact one_ne_zero
  obtain ⟨σ, u, hu⟩ := exists_perm_units_of_isNaturalBasis_of_isPerfect
    (stdBasis (1 : Matrix (Fin 2) (Fin 2) ℂ)) bA (isNaturalBasis_stdBasis _) hbA hperf
  have hdiagA : structureMatrix bA = Matrix.diagonal fun i ↦ (u i : ℂ) := by
    ext i j; have hmon := structureMatrix_eq_of_monomial_basis hu i j
    rw [structureMatrix_stdBasis] at hmon
    by_cases hij : i = j
    · subst hij; simp only [Matrix.one_apply_eq, mul_one, Matrix.diagonal_apply_eq] at hmon ⊢
      exact mul_left_cancel₀ (u i).ne_zero (by linear_combination hmon)
    · simp only [Matrix.one_apply_ne (σ.injective.ne hij), mul_zero,
        Matrix.diagonal_apply_ne _ hij] at hmon ⊢
      exact (mul_eq_zero.mp hmon).resolve_left (u j).ne_zero
  have : (nhdsWithin (0 : ℝ) (Set.Ioc 0 1)).NeBot := nhdsWithin_Ioc_zero_neBot
  have hoffB : ∀ i j : Fin 2, i ≠ j → structureMatrix bB i j = 0 := fun i j hij ↦
    eq_of_tendsto_of_frequently_eq (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp htend i) j)
      (eventually_mem_nhdsWithin.frequently.mono fun t ht ↦ by
        rw [hdiagA]; exact basisChangeMatrix_offDiag_eq_zero_of_diag_fin2 (fun k ↦ (u k).ne_zero)
          (hdiagA ▸ hnat t ht) hij)
  have hsq0 : ∀ i : Fin 2, bB i * bB i = 0 := fun i ↦ by
    have hbi_sq : bB i * bB i = structureMatrix bB i i • bB i := by
      rw [mul_self_eq_sum_structureMatrix bB i, Finset.sum_eq_single i
        (fun j _ hji ↦ by rw [hoffB i j hji.symm, zero_smul])
        (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
    have hfour : (bB i * bB i) * (bB i * bB i) = 0 := funext fun k ↦ by
      have h0 : (bB i * bB i) 0 = 0 := by
        rw [ofMatrix_mul_apply, Fin.sum_univ_two]; simp
      rw [ofMatrix_zero_apply, ofMatrix_mul_apply, Fin.sum_univ_two, h0]
      fin_cases k <;> simp
    rw [hbi_sq, smul_mul_assoc, mul_smul_comm, hbi_sq, smul_smul, smul_smul] at hfour
    have hc0 : structureMatrix bB i i = 0 := by
      rcases mul_eq_zero.mp ((smul_eq_zero.mp hfour).resolve_right (bB.ne_zero i)) with h2 | hc
      · exact (mul_eq_zero.mp h2).elim id id
      · exact hc
    rw [hbi_sq, hc0, zero_smul]
  have hall_zero : stdBasis (mu2_2 ℂ) 0 * stdBasis (mu2_2 ℂ) 0 = 0 := by
    rw [hbB.mul_eq_sum_repr]; exact Finset.sum_eq_zero fun i _ ↦ by simp [hsq0 i]
  have h1 : (stdBasis (mu2_2 ℂ) 0 * stdBasis (mu2_2 ℂ) 0) 1 = 1 := by
    rw [stdBasis_mul_self]; simp
  rw [hall_zero, ofMatrix_zero_apply] at h1; exact zero_ne_one h1

/-- Matrix-level corollary of `example5_8_not_formalDegeneration_mu1_mu3`. -/
theorem example5_8_not_matrixDegeneratesTo_mu1_mu3 :
    ¬ MatrixDegeneratesTo (1 : Matrix (Fin 2) (Fin 2) ℂ) (mu2_2 ℂ) :=
  fun h ↦ example5_8_not_formalDegeneration_mu1_mu3 h.formalDegeneration

/-- **Non-transitivity of `FormalDegeneration`** (Example 5.8). -/
theorem not_transitive_formalDegeneration :
    ¬ ∀ M₁ M₂ M₃ : Matrix (Fin 2) (Fin 2) ℂ,
      FormalDegeneration ℂ (OfMatrix M₁) (OfMatrix M₂) →
      FormalDegeneration ℂ (OfMatrix M₂) (OfMatrix M₃) →
      FormalDegeneration ℂ (OfMatrix M₁) (OfMatrix M₃) := fun htrans ↦
  example5_8_not_formalDegeneration_mu1_mu3
    (htrans 1 (matE1 ℂ) (mu2_2 ℂ) example5_8_mu1_degeneratesTo_mu2.formalDegeneration
      example5_8_mu2_degeneratesTo_mu3.formalDegeneration)

/-- Family $g_t = \mathrm{diag}(1, t^{-1})$ in Example 5.8 / Remark 5.9 (extended by $1$ at
$t = 0$). -/
noncomputable def example5_8G' : ℝ → GL (Fin 2) ℂ := diagMonomialGL ℂ ![0, -1]

/-- **Remark 5.9 (first part)**: in Example 5.8, $h_t g_t$ (`g_t = diag(1, t⁻¹)`) does not define
a natural basis change of $\mu_1 = I_2$ for any $t \in (0, 1]$. -/
theorem remark5_9_not_isNaturalBasisChange_comp {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    ¬ IsNaturalBasisChange (1 : Matrix (Fin 2) (Fin 2) ℂ) (example5_8H t * example5_8G' t) := by
  rw [isNaturalBasisChange_iff]; intro hnat
  have h := hnat 0 1 (by decide) 1
  have hc : algebraMap ℝ ℂ t ≠ 0 := (map_ne_zero (algebraMap ℝ ℂ)).mpr ht.1.ne'
  simp only [Fin.sum_univ_two, Matrix.one_apply, zero_ne_one, ↓reduceIte, zero_mul, one_mul,
    zero_add, mul_inv_rev, Units.val_mul, example5_8G', diagMonomialGL_of_ne_zero ht.1.ne',
    coe_diagGL_inv, Matrix.mul_apply, Matrix.diagonal_apply, Fin.isValue, one_ne_zero,
    example5_8H_inv_apply ht.1.ne', Matrix.cons_val_one, Matrix.cons_val_zero, zpow_neg, zpow_one,
    inv_inv, unitOfReal_coe, add_zero] at h
  exact pow_ne_zero 3 hc (by linear_combination -h)

/-- First diagonal family $g_t = \mathrm{diag}(1, t, t^2)$ in Remark 5.9. -/
noncomputable def remark5_9G : ℝ → GL (Fin 3) ℂ := diagMonomialGL ℂ ![0, 1, 2]

/-- Second diagonal family $h_t = \mathrm{diag}(1, t, 1)$ in Remark 5.9. -/
noncomputable def remark5_9H : ℝ → GL (Fin 3) ℂ := diagMonomialGL ℂ ![0, 1, 0]

/-- In Remark 5.9, $g_t = \mathrm{diag}(1, t, t^2)$ degenerates $\mu_{3,4}$ (`mu3 ℂ 3`) to an
evolution algebra isomorphic to $\mu_{3,2}$ (`mu3 ℂ 1`). -/
theorem remark5_9_formalDegeneration_mu3_4_mu3_2 :
    FormalDegeneration ℂ (OfMatrix (mu3 ℂ 3)) (OfMatrix (mu3 ℂ 1)) := by
  let L : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j ↦ if i = 1 ∧ j = 2 then 1 else 0
  have hd : MatrixDegeneratesTo (mu3 ℂ 3) L :=
    (diagLaurent (mu3 ℂ 3) L ![0, 1, 2]
      (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all)
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [L])).matrixDegeneratesTo
  let σ : Equiv.Perm (Fin 3) :=
    { toFun := ![2, 0, 1], invFun := ![1, 2, 0]
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  have hsub : L.submatrix σ.symm σ.symm = mu3 ℂ 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [L, σ]
  exact (FormalDegeneration.congr (NonUnitalAlgEquiv.refl ℂ _)
    (hsub ▸ ofMatrixReindexEquiv L σ)).mp hd.formalDegeneration

/-- In Remark 5.9, $h_t = \mathrm{diag}(1, t, 1)$ degenerates $\mu_{3,2}$ (`mu3 ℂ 1`) to
$\mu_{3,1}$ (`mu3 ℂ 0`). -/
theorem remark5_9_matrixDegeneratesTo_mu3_2_mu3_1 : MatrixDegeneratesTo (mu3 ℂ 1) (mu3 ℂ 0) :=
  (diagLaurent (mu3 ℂ 1) (mu3 ℂ 0) ![0, 1, 0]
    (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)).matrixDegeneratesTo

/-- **Remark 5.9 (second part, naturalness)**: $h_t g_t = \mathrm{diag}(1, t^2, t^2)$ defines a
natural basis change of $\mu_{3,4}$ (`mu3 ℂ 3`) for all $t \in (0, 1]$. -/
theorem remark5_9_isNaturalBasisChange_comp {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    IsNaturalBasisChange (mu3 ℂ 3) (remark5_9H t * remark5_9G t) := by
  rw [remark5_9H, remark5_9G, diagMonomialGL_mul, diagMonomialGL_of_ne_zero ht.1.ne']
  exact isNaturalBasisChange_diagGL _ _

/-- **Remark 5.9 (second part, divergence)**: $(h_t g_t) \cdot \mu_{3,4}$ has $(1, 2)$-entry
$t^{-2}$ and therefore fails to converge to any limiting matrix as $t \to 0^+$. -/
theorem remark5_9_not_tendsto_comp (L : Matrix (Fin 3) (Fin 3) ℂ) :
    ¬ Filter.Tendsto (fun t ↦ basisChangeMatrix (mu3 ℂ 3) (remark5_9H t * remark5_9G t))
      (nhdsWithin 0 (Set.Ioc 0 1)) (nhds L) := by
  intro htend
  let F := nhdsWithin (0 : ℝ) (Set.Ioc 0 1)
  have : F.NeBot := nhdsWithin_Ioc_zero_neBot
  have ht12 := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp htend 1) 2
  have ht_sq : Filter.Tendsto (fun t : ℝ ↦ (algebraMap ℝ ℂ t) ^ 2) F (nhds 0) := by
    have h0 : (algebraMap ℝ ℂ 0) ^ 2 = 0 := by simp
    exact h0 ▸ (((continuous_algebraMap_rclike ℂ).pow 2).tendsto 0).mono_left nhdsWithin_le_nhds
  have hmul0 : Filter.Tendsto (fun t : ℝ ↦ (algebraMap ℝ ℂ t) ^ 2 *
      basisChangeMatrix (mu3 ℂ 3) (remark5_9H t * remark5_9G t) 1 2) F (nhds 0) := by
    simpa using ht_sq.mul ht12
  have hev1 : (fun t : ℝ ↦ (algebraMap ℝ ℂ t) ^ 2 *
      basisChangeMatrix (mu3 ℂ 3) (remark5_9H t * remark5_9G t) 1 2) =ᶠ[F] fun _ ↦ (1 : ℂ) := by
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    have hc : algebraMap ℝ ℂ t ≠ 0 := (map_ne_zero (algebraMap ℝ ℂ)).mpr ht.1.ne'
    rw [remark5_9H, remark5_9G, diagMonomialGL_mul]
    simp only [diagMonomialGL_of_ne_zero ht.1.ne', basisChangeMatrix_diagGL,
      Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.tail_cons, show (0 : ℤ) + 2 = (2 : ℕ) by rfl, show (1 : ℤ) + 1 = (2 : ℕ) by rfl,
      zpow_natCast, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, unitOfReal_coe,
      mu3_apply_3, Fin.isValue, one_ne_zero, false_and, and_self, or_true, ↓reduceIte, mul_one]
    field_simp
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds.congr' hev1.symm) hmul0)

end NonTransitivity

end Papers.arxiv_2512_07002
