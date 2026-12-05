module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Petr, Pavel Turek, "The wreath matrix",
   arXiv:2501.07269, https://arxiv.org/abs/2501.07269. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_07269.RepTheoryPhi
public import Papers.arxiv_2501_07269.CountingLambda

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.RepresentationTheory.Irreducible

/-!
# Spectral Decomposition of `V = ℂ[Wreath n k]` and Schur's Lemma (`wreathOpℂ`)

This module formalizes the `W_l = Φ(V_l)` and `E_i = Φ(U_i)` decomposition inside
`V = ℂ[Wreath n k]` (`main.tex:358-404`), the `S_n`-equivariant complex linear operator
`wreathOpℂ` induced by `wreathMatrix n k`, its positive definiteness on `W`, and Schur's lemma
producing the eigenvalues `wreathEigenvalue n i k` on `E_i` (`main.tex:406-414`), together with
the dimension formula `dim W = C(n, k) - n + 1` (`main.tex:643`). Eigenvalue multiplicities on
the real symmetric matrix are proved downstream in
`RepTheoryMultiplicities`.

## Main declarations

* `wreathSubmoduleWl`, `wVecComplexOf`, `wreathEigenspace`, `wreathEigenspaceSubrep`:
  `W_l = Φ(V_l)`, `w_A = ∑_{A ⊆ B} w_B`, and irreducible `S_n`-submodules `E_i = Φ(U_i)`.
* `finrank_wreathEigenspace_zero`, `finrank_wreathEigenspace`, `finrank_wreathSubmoduleW`:
  dimensions `dim E_0 = 1`, `dim E_l = C(n, l) - C(n, l - 1)`, and `dim W = C(n, k) - n + 1`.
* `wreathOpℂ`, `wreathOpℂ_equivariant`, `wreathOpℂ_posDef_on_W`, `range_wreathOpℂ_eq_W`:
  the wreath operator, its `S_n`-equivariance, positivity on `W`, and `ker α ⊕ W = V`.
* `wreathEigenvalue`, `wreathEigenvalue_pos`, `wreathOpℂ_eq_smul_wreathEigenvalue`,
  `wreathEigenvalue_zero_eq_rowSum`, `wreathEigenvalue_zero_eq_eigenvalues₀`,
  `wreathEigenvalue_zero_int`: positive eigenvalues `λ_l` on `E_l` and identification of `λ_0`
  with the Perron–Frobenius row sum.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2501.07269`), Section 3
(lines 358–414, `\label{pr:multiplicities}` Schur step) and Section 5
(line 643, codimension of `ker M`).

## Formalization Notes

None in this module. (The `k = 1` / `(3, 1)` boundary clarification for `\label{pr:multiplicities}`
is formalized in `RepTheoryMultiplicities`.)
-/

public section

open scoped BigOperators Finset Matrix

namespace Papers.arxiv_2501_07269

private lemma natCast_factorial_neZero (d : ℕ) : NeZero (d.factorial : ℂ) :=
  ⟨Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)⟩

private lemma wreathRep_eq_zmod (n k : ℕ) [NeZero n] (σ : Equiv.Perm (Fin n))
    (v : MonoidAlgebra ℂ (Wreath n k)) :
    wreathRep n k σ v = wreathRepZMod n k (permFinEquivZMod n σ) v := by
  induction v using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single ℱ c => simp

private noncomputable def phiIntertwining' (n k : ℕ) [NeZero n] :
    Representation.IntertwiningMap (sliceRep n k) (wreathRep n k) where
  toLinearMap := phiMap n k
  isIntertwining' σ := LinearMap.ext fun v ↦ phiMap_equivariant n k σ v

/-! ### 1. Submodules `W_l`, `E_i`, and Vectors `w_A` (`main.tex:358-404`) -/

/-- The `S_n`-submodule `W_l = Φ(V_l) ≤ V = ℂ[Wreath n k]` (`main.tex:358`). -/
noncomputable def wreathSubmoduleWl (n l k : ℕ) [NeZero n] :
    Submodule ℂ (MonoidAlgebra ℂ (Wreath n k)) :=
  (LinearMap.range (inclMap n l k)).map (phiMap n k)

theorem wreathSubmoduleWl_self (n k : ℕ) [NeZero n] :
    wreathSubmoduleWl n k k = wreathSubmoduleW n k := by
  rw [wreathSubmoduleWl, inclMap_self, LinearMap.range_eq_top.mpr Function.surjective_id,
    Submodule.map_top, range_phiMap]

theorem wreathSubmoduleWl_mono {n l l' k : ℕ} [NeZero n] (hll' : l ≤ l') (hl'k : l' ≤ k)
    (hkn : k ≤ n) :
    wreathSubmoduleWl n l k ≤ wreathSubmoduleWl n l' k := by
  refine Submodule.map_mono ?_
  rw [← inclMap_comp hll' hl'k hkn]
  exact LinearMap.range_comp_le_range _ _

/-- The `l`-subset wreath vector `w_A = C(n - l, k - l) Φ(inclMap v_A)` (`main.tex:358`). -/
noncomputable def wVecComplexOf (n l k : ℕ) [NeZero n] (A : Johnson.Slice (ZMod n) l) :
    MonoidAlgebra ℂ (Wreath n k) :=
  ((n - l).choose (k - l) : ℂ) • phiMap n k (inclMap n l k (sliceBasisVec n l A))

theorem wVecComplexOf_eq_sum {n l k : ℕ} [NeZero n] (hlk : l ≤ k) (hkn : k ≤ n)
    (A : Johnson.Slice (ZMod n) l) :
    wVecComplexOf n l k A =
      ∑ B : Johnson.Slice (ZMod n) k, if A.1 ⊆ B.1 then wVecComplex n k B else 0 := by
  have hc : ((n - l).choose (k - l) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [wVecComplexOf, inclMap_apply_single, map_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
    map_sum]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  split_ifs <;> simp

theorem wVecComplexOf_self (n k : ℕ) [NeZero n] (T : Johnson.Slice (ZMod n) k) :
    wVecComplexOf n k k T = wVecComplex n k T := by
  simp [wVecComplexOf, inclMap_self]

theorem wVecComplexOf_mem_wreathSubmoduleWl (n l k : ℕ) [NeZero n]
    (A : Johnson.Slice (ZMod n) l) :
    wVecComplexOf n l k A ∈ wreathSubmoduleWl n l k :=
  ⟨inclMap n l k (((n - l).choose (k - l) : ℂ) • sliceBasisVec n l A),
    ⟨_, rfl⟩, by rw [map_smul, map_smul, wVecComplexOf]⟩

theorem span_wVecComplexOf_eq_wreathSubmoduleWl {n l k : ℕ} [NeZero n] (hlk : l ≤ k)
    (hkn : k ≤ n) :
    Submodule.span ℂ (Set.range (wVecComplexOf n l k)) = wreathSubmoduleWl n l k := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨A, rfl⟩
    exact wVecComplexOf_mem_wreathSubmoduleWl n l k A
  · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    have hc : ((n - l).choose (k - l) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    induction v using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add]; exact Submodule.add_mem _ hx hy
    | single A c =>
      have hsm : MonoidAlgebra.single A c =
          (c * ((n - l).choose (k - l) : ℂ)⁻¹) •
            (((n - l).choose (k - l) : ℂ) • sliceBasisVec n l A) := by
        rw [smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one, sliceBasisVec_def,
          MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      have hw : phiMap n k (inclMap n l k (((n - l).choose (k - l) : ℂ) • sliceBasisVec n l A)) =
          wVecComplexOf n l k A := by
        rw [map_smul, map_smul, wVecComplexOf]
      rw [hsm, map_smul, map_smul, hw]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨A, rfl⟩)

theorem wreathRepZMod_wVecComplexOf {n l k : ℕ} [NeZero n] (π : Equiv.Perm (ZMod n))
    (A : Johnson.Slice (ZMod n) l) :
    wreathRepZMod n k π (wVecComplexOf n l k A) = wVecComplexOf n l k (permSlice π A) := by
  rw [wVecComplexOf, wVecComplexOf, map_smul, ← phiMap_equivariant_zmod, inclMap_def]
  simp only [LinearMap.smul_apply, map_smul, sliceBasisVec_def]
  rw [← upSumMap_equivariant_zmod, sliceRepZMod_apply_single]

theorem wreathRep_wVecComplexOf {n l k : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n))
    (A : Johnson.Slice (ZMod n) l) :
    wreathRep n k σ (wVecComplexOf n l k A) =
      wVecComplexOf n l k (permSlice (permFinEquivZMod n σ) A) := by
  rw [wreathRep_eq_zmod]
  exact wreathRepZMod_wVecComplexOf (permFinEquivZMod n σ) A

/-- The `S_n`-isotypic submodule `E_i = Φ(U_i^{(k)}) ≤ V` (`main.tex:358`). -/
noncomputable def wreathEigenspace (n i k : ℕ) [NeZero n] (hik : i ≤ k) (hk : 2 * k ≤ n) :
    Submodule ℂ (MonoidAlgebra ℂ (Wreath n k)) :=
  ((sliceIsotypic n k (Nat.Partition.twoRow n i (by omega))).toSubmodule).map (phiMap n k)

theorem wreathEigenspace_one_eq_bot {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (h2k : 2 * k < n) :
    wreathEigenspace n 1 k hk1 h2k.le = ⊥ := by
  rw [wreathEigenspace, ← ker_phiMap hk1 h2k]
  exact (Submodule.eq_bot_iff _).mpr fun _ ⟨u, hu, h⟩ ↦ h ▸ LinearMap.mem_ker.mp hu

theorem wreathEigenspace_eq_inf_spechtIsotypic {n i k : ℕ} [NeZero n] (hik : i ≤ k)
    (hk : 2 * k ≤ n) :
    wreathEigenspace n i k hik hk =
      wreathSubmoduleW n k ⊓
        (TauCeti.spechtIsotypicComponent (wreathRep n k)
          (Nat.Partition.twoRow n i (by omega))).toSubmodule := by
  have _ := natCast_factorial_neZero n
  let μ := Nat.Partition.twoRow n i (by omega)
  refine le_antisymm ?_ ?_
  · refine le_inf ?_ ?_
    · rw [← range_phiMap]
      rintro _ ⟨u, _, rfl⟩
      exact ⟨u, rfl⟩
    · rintro _ ⟨u, hu, rfl⟩
      rw [Subrepresentation.mem_toSubmodule]
      change phiIntertwining' n k u ∈ TauCeti.spechtIsotypicComponent (wreathRep n k) μ
      change u ∈ sliceIsotypic n k μ at hu
      rw [TauCeti.mem_spechtIsotypicComponent_iff]
      rw [sliceIsotypic_def, TauCeti.mem_spechtIsotypicComponent_iff] at hu
      rw [← (phiIntertwining' n k).apply_asAlgebraHom, hu]
  · rintro y ⟨hyW, hy_iso⟩
    rw [← range_phiMap] at hyW
    obtain ⟨v, rfl⟩ := hyW
    have hy' : (phiMap n k) v ∈ TauCeti.spechtIsotypicComponent (wreathRep n k) μ := hy_iso
    rw [TauCeti.mem_spechtIsotypicComponent_iff] at hy'
    refine ⟨(sliceRep n k).asAlgebraHom (TauCeti.spechtBlockIdempotent ℂ μ) v, ?_, ?_⟩
    · change (sliceRep n k).asAlgebraHom (TauCeti.spechtBlockIdempotent ℂ μ) v ∈ sliceIsotypic n k μ
      rw [sliceIsotypic_def, TauCeti.mem_spechtIsotypicComponent_iff, ← mul_apply_eq_comp,
        ← map_mul, TauCeti.spechtBlockIdempotent_mul_self]
    · change phiIntertwining' n k
          ((sliceRep n k).asAlgebraHom (TauCeti.spechtBlockIdempotent ℂ μ) v) =
        phiIntertwining' n k v
      rw [(phiIntertwining' n k).apply_asAlgebraHom]
      exact hy'

/-- `E_i` bundled as a `Subrepresentation (wreathRep n k)`. -/
noncomputable def wreathEigenspaceSubrep (n i k : ℕ) [NeZero n] (hik : i ≤ k)
    (hk : 2 * k ≤ n) : Subrepresentation (wreathRep n k) where
  toSubmodule := wreathEigenspace n i k hik hk
  apply_mem_toSubmodule σ := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨sliceRep n k σ u, (sliceIsotypic n k _).apply_mem_toSubmodule σ hu, ?_⟩
    exact phiMap_equivariant n k σ u

/-- `S_n`-equivariant equivalence `U_i^{(k)} ≃ E_i` for `i ≤ k`, `i ≠ 1`, `2 * k < n`. -/
noncomputable def wreathEigenspaceSubrep_equiv {n i k : ℕ} [NeZero n] (hk1 : 1 ≤ k)
    (h2k : 2 * k < n) (hik : i ≤ k) (hi1 : i ≠ 1) :
    (sliceIsotypic n k (Nat.Partition.twoRow n i (by omega))).toRepresentation.Equiv
      (wreathEigenspaceSubrep n i k hik h2k.le).toRepresentation :=
  let U := (sliceIsotypic n k (Nat.Partition.twoRow n i (by omega))).toSubmodule
  let f : U →ₗ[ℂ] (wreathEigenspaceSubrep n i k hik h2k.le).toSubmodule :=
    (phiMap n k).restrict fun _ hu ↦ ⟨_, hu, rfl⟩
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u, hu⟩ h0
    have hker : u ∈ LinearMap.ker (phiMap n k) := LinearMap.mem_ker.mpr (Subtype.ext_iff.mp h0)
    rw [ker_phiMap hk1 h2k] at hker
    have hVk := isInternal_sliceIsotypic_twoRow (n := n) (l := k) h2k.le
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hVk
    have hdisj := hVk.1
    have hdisj' : Disjoint U
        (sliceIsotypic n k (Nat.Partition.twoRow n 1 (by omega))).toSubmodule :=
      (hdisj ⟨i, Nat.lt_succ_of_le hik⟩).mono_right
        (le_iSup₂ (f := fun (j : Fin (k + 1)) (_ : j ≠ ⟨i, Nat.lt_succ_of_le hik⟩) ↦
          (sliceIsotypic n k (Nat.Partition.twoRow n j.1 (by omega))).toSubmodule)
          ⟨1, Nat.lt_succ_of_le hk1⟩ (fun h ↦ hi1 (Fin.mk.inj h).symm))
    exact Subtype.ext (Submodule.disjoint_def.mp hdisj' u hu hker)
  have hsurj : Function.Surjective f := by
    rintro ⟨_, u, hu, rfl⟩
    exact ⟨⟨u, hu⟩, rfl⟩
  { toLinearEquiv := LinearEquiv.ofBijective f ⟨hinj, hsurj⟩
    isIntertwining' := fun σ ↦ LinearMap.ext fun ⟨u, hu⟩ ↦
      Subtype.ext (phiMap_equivariant n k σ u) }

theorem isIrreducible_wreathEigenspaceSubrep {n i k : ℕ} [NeZero n] (hk1 : 1 ≤ k)
    (h2k : 2 * k < n) (hik : i ≤ k) (hi1 : i ≠ 1) :
    Representation.IsIrreducible (wreathEigenspaceSubrep n i k hik h2k.le).toRepresentation := by
  have hIrr := (isIrreducible_sliceIsotypic_twoRow (n := n) h2k.le hik).1
  let e := wreathEigenspaceSubrep_equiv hk1 h2k hik hi1
  exact Representation.isIrreducible_of_linearEquiv e.toLinearEquiv
    (fun g v ↦ e.toIntertwiningMap.isIntertwining _ _ g v) hIrr

theorem finrank_wreathEigenspace_zero {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (h2k : 2 * k < n) :
    Module.finrank ℂ (wreathEigenspace n 0 k (Nat.zero_le k) h2k.le) = 1 := by
  change Module.finrank ℂ (wreathEigenspaceSubrep n 0 k (Nat.zero_le k) h2k.le).toSubmodule = 1
  rw [← (wreathEigenspaceSubrep_equiv (i := 0) hk1 h2k
    (Nat.zero_le k) (by decide)).toLinearEquiv.finrank_eq]
  have hmap := map_inclMap_sliceIsotypic_twoRow (n := n) (i := 0) (l := 0) (k := k)
    le_rfl (Nat.zero_le k) h2k.le
  have h0Int := isInternal_sliceIsotypic_twoRow (n := n) (l := 0) (by omega)
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at h0Int
  have htop : (sliceIsotypic n 0 (Nat.Partition.twoRow n 0 (by omega))).toSubmodule = ⊤ :=
    le_antisymm le_top (by
      rw [← h0Int.2]
      exact iSup_le fun i ↦ by rw [show i = 0 from Fin.ext (by omega)]; rfl)
  rw [← hmap, htop, Submodule.map_top,
    LinearMap.finrank_range_of_inj (inclMap_injective (Nat.zero_le k) h2k.le),
    finrank_sliceModule, Nat.choose_zero_right]

theorem finrank_wreathEigenspace {n i k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (h2k : 2 * k < n)
    (hi1 : 1 ≤ i) (hik : i ≤ k) (hine1 : i ≠ 1) :
    Module.finrank ℂ (wreathEigenspace n i k hik h2k.le) = n.choose i - n.choose (i - 1) := by
  change Module.finrank ℂ (wreathEigenspaceSubrep n i k hik h2k.le).toSubmodule =
    n.choose i - n.choose (i - 1)
  rw [← (wreathEigenspaceSubrep_equiv hk1 h2k hik hine1).toLinearEquiv.finrank_eq]
  exact finrank_sliceIsotypic_twoRow hi1 hik h2k.le

/-- The all-ones vector `∑_{ℱ ∈ Wreath n k} e_ℱ` inside `V = ℂ[Wreath n k]`. -/
noncomputable def allOnesComplex (n k : ℕ) [NeZero n] : MonoidAlgebra ℂ (Wreath n k) :=
  ∑ ℱ : Wreath n k, MonoidAlgebra.single ℱ 1

theorem allOnesComplex_coeff (n k : ℕ) [NeZero n] (ℱ : Wreath n k) :
    (allOnesComplex n k).coeff ℱ = 1 := by
  rw [allOnesComplex, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    Finset.sum_eq_single ℱ (fun _ _ h ↦ by simp [h]) (by simp)]
  simp

theorem allOnesComplex_ne_zero (n k : ℕ) [NeZero n] : allOnesComplex n k ≠ 0 := by
  intro h0
  have hc := congrArg (fun v : MonoidAlgebra ℂ (Wreath n k) ↦ v.coeff (wreathId n k)) h0
  simp [allOnesComplex_coeff] at hc

theorem wreathEigenspace_zero_eq_span_allOnes {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k)
    (h2k : 2 * k < n) :
    wreathEigenspace n 0 k (Nat.zero_le k) h2k.le = Submodule.span ℂ {allOnesComplex n k} := by
  have h1 : allOnesComplex n k ∈ wreathEigenspace n 0 k (Nat.zero_le k) h2k.le := by
    let A₀ : Johnson.Slice (ZMod n) 0 := ⟨∅, Finset.card_empty⟩
    have hcoeff : ∀ ℱ : Wreath n k, (wVecComplexOf n 0 k A₀).coeff ℱ =
        ((n / Nat.gcd n k : ℕ) : ℂ) := fun ℱ ↦ by
      rw [wVecComplexOf_eq_sum (Nat.zero_le k) (by omega), MonoidAlgebra.coeff_sum,
        Finsupp.finsetSum_apply]
      have hterm : ∀ B : Johnson.Slice (ZMod n) k,
          (if A₀.1 ⊆ B.1 then wVecComplex n k B else 0).coeff ℱ =
            if B.1 ∈ ℱ.val then (1 : ℂ) else 0 := fun B ↦ by
        have hsub : A₀.1 ⊆ B.1 := Finset.empty_subset _
        rw [ite_eq_left hsub, wVecComplex_coeff]
      simp_rw [hterm, Finset.sum_boole]
      congr 1
      rw [← card_wreath_val hk1 (by omega : k ≤ n) ℱ]
      exact Finset.card_bij (fun B _ ↦ B.1) (fun _ hB ↦ (Finset.mem_filter.mp hB).2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        fun S hS ↦ ⟨⟨S, card_mem_wreath_val (by omega) hS⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩, rfl⟩
    have hw_eq : wVecComplexOf n 0 k A₀ =
        ((n / Nat.gcd n k : ℕ) : ℂ) • allOnesComplex n k := by
      ext ℱ
      simp [hcoeff ℱ, allOnesComplex_coeff]
    have hmem : wVecComplexOf n 0 k A₀ ∈
        wreathEigenspace n 0 k (Nat.zero_le k) h2k.le := by
      have h0Int := isInternal_sliceIsotypic_twoRow (n := n) (l := 0) (by omega)
      rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at h0Int
      have h0top : (sliceIsotypic n 0 (Nat.Partition.twoRow n 0 (by omega))).toSubmodule = ⊤ :=
        le_antisymm le_top (by
          rw [← h0Int.2]
          exact iSup_le fun i ↦ by rw [show i = 0 from Fin.ext (by omega)]; rfl)
      have hmap := map_inclMap_sliceIsotypic_twoRow (n := n) (i := 0) (l := 0) (k := k)
        le_rfl (Nat.zero_le k) h2k.le
      rw [h0top, Submodule.map_top] at hmap
      rw [wreathEigenspace, ← hmap]
      refine Submodule.mem_map.mpr ⟨inclMap n 0 k (((n - 0).choose (k - 0) : ℂ) •
        sliceBasisVec n 0 A₀), ⟨_, rfl⟩, ?_⟩
      rw [map_smul, map_smul, wVecComplexOf]
    have hdiv_ne : ((n / Nat.gcd n k : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (div_pos_of_dvd (Nat.gcd_dvd_left n k)).ne'
    rw [hw_eq] at hmem
    simpa [smul_smul, inv_mul_cancel₀ hdiv_ne] using
      (wreathEigenspace n 0 k (Nat.zero_le k) h2k.le).smul_mem
        ((n / Nat.gcd n k : ℕ) : ℂ)⁻¹ hmem
  refine (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (by simpa using h1)) ?_).symm
  rw [finrank_wreathEigenspace_zero hk1 h2k, finrank_span_singleton (allOnesComplex_ne_zero n k)]

theorem wreathSubmoduleWl_eq_iSup_wreathEigenspace {n l k : ℕ} [NeZero n] (hlk : l ≤ k)
    (h2k : 2 * k < n) :
    wreathSubmoduleWl n l k =
      ⨆ i : Fin (l + 1), wreathEigenspace n i.1 k (by omega) h2k.le := by
  rw [wreathSubmoduleWl, range_inclMap_eq_iSup_sliceIsotypic hlk h2k.le, Submodule.map_iSup]
  rfl

theorem iSupIndep_wreathEigenspace {n k : ℕ} [NeZero n] (hk : 2 * k ≤ n) :
    iSupIndep fun i : Fin (k + 1) ↦
      wreathEigenspace n i.1 k (Nat.le_of_lt_succ i.2) hk := by
  have _ := natCast_factorial_neZero n
  have hall := TauCeti.isInternal_spechtIsotypicComponent (wreathRep n k)
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hall
  have htwo : Function.Injective fun i : Fin (k + 1) ↦
      Nat.Partition.twoRow n i.1 (by omega) := fun i₁ i₂ h ↦ Fin.ext (Nat.Partition.twoRow_inj h)
  refine (hall.1.comp htwo).mono fun i ↦ ?_
  rw [wreathEigenspace_eq_inf_spechtIsotypic]
  exact inf_le_right

theorem disjoint_wreathSubmoduleWl_pred_wreathEigenspace {n l k : ℕ} [NeZero n]
    (hl1 : 1 ≤ l) (hlk : l ≤ k) (h2k : 2 * k < n) :
    Disjoint (wreathSubmoduleWl n (l - 1) k) (wreathEigenspace n l k hlk h2k.le) := by
  rw [wreathSubmoduleWl_eq_iSup_wreathEigenspace (by omega) h2k]
  have hind := iSupIndep_wreathEigenspace (n := n) (k := k) h2k.le
  have hle : (⨆ i : Fin ((l - 1) + 1),
        wreathEigenspace n i.1 k (by omega) h2k.le) ≤
      ⨆ (j : Fin (k + 1)) (_ : j ≠ ⟨l, Nat.lt_succ_of_le hlk⟩),
        wreathEigenspace n j.1 k (Nat.le_of_lt_succ j.2) h2k.le := by
    refine iSup_le fun i ↦ ?_
    have hne : (⟨i.1, by omega⟩ : Fin (k + 1)) ≠ ⟨l, Nat.lt_succ_of_le hlk⟩ := by
      intro h; have := Fin.mk.inj h; omega
    exact le_iSup₂ (f := fun (j : Fin (k + 1)) (_ : j ≠ ⟨l, Nat.lt_succ_of_le hlk⟩) ↦
      wreathEigenspace n j.1 k (Nat.le_of_lt_succ j.2) h2k.le) ⟨i.1, by omega⟩ hne
  exact (hind ⟨l, Nat.lt_succ_of_le hlk⟩).symm.mono_left hle

theorem sup_wreathSubmoduleWl_pred_wreathEigenspace {n l k : ℕ} [NeZero n]
    (hl1 : 1 ≤ l) (hlk : l ≤ k) (h2k : 2 * k < n) :
    wreathSubmoduleWl n (l - 1) k ⊔ wreathEigenspace n l k hlk h2k.le =
      wreathSubmoduleWl n l k := by
  rw [wreathSubmoduleWl_eq_iSup_wreathEigenspace (by omega) h2k,
    wreathSubmoduleWl_eq_iSup_wreathEigenspace hlk h2k]
  refine le_antisymm ?_ ?_
  · refine sup_le (iSup_le fun i ↦ le_iSup (fun j : Fin (l + 1) ↦
      wreathEigenspace n j.1 k (by omega) h2k.le) ⟨i.1, by omega⟩)
      (le_iSup (fun j : Fin (l + 1) ↦
        wreathEigenspace n j.1 k (by omega) h2k.le) ⟨l, by omega⟩)
  · refine iSup_le fun j ↦ ?_
    by_cases hjl : j.1 = l
    · rw [show j = ⟨l, Nat.lt_succ_self l⟩ from Fin.ext hjl]; exact le_sup_right
    · exact le_trans (le_iSup (fun i : Fin ((l - 1) + 1) ↦
        wreathEigenspace n i.1 k (by omega) h2k.le) ⟨j.1, by omega⟩) le_sup_left

private lemma le_choose_of_one_le {N k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ N - 1) : N ≤ N.choose k := by
  induction N generalizing k with
  | zero => omega
  | succ m ih =>
    cases k with
    | zero => omega
    | succ k' =>
      by_cases h0 : k' = 0
      · subst h0; simp
      · by_cases htop : k' + 1 = m
        · rw [htop, Nat.choose_succ_self_right]
        · rw [Nat.choose_succ_succ]
          simp only [Nat.succ_eq_add_one]
          have h1 := ih (k := k') (by omega) (by omega)
          have h2 := Nat.choose_pos (by omega : k' + 1 ≤ m)
          omega

theorem finrank_wreathSubmoduleW {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (h2k : 2 * k < n) :
    Module.finrank ℂ (wreathSubmoduleW n k) = n.choose k - n + 1 := by
  have hrk := LinearMap.finrank_range_add_finrank_ker (phiMap n k)
  rw [range_phiMap, ker_phiMap hk1 h2k, finrank_sliceModule,
    finrank_sliceIsotypic_twoRow le_rfl hk1 h2k.le, Nat.choose_one_right,
    Nat.choose_zero_right] at hrk
  have hle : n ≤ n.choose k := le_choose_of_one_le hk1 (by omega)
  omega

/-! ### 2. Wreath Operator `wreathOpℂ`, Schur's Lemma, and `\label{pr:multiplicities}` -/

/-- The `ℂ`-linear endomorphism `α` of `V = ℂ[Wreath n k]` induced by `wreathMatrix n k`. -/
noncomputable def wreathOpℂ (n k : ℕ) [NeZero n] :
    Module.End ℂ (MonoidAlgebra ℂ (Wreath n k)) :=
  (MonoidAlgebra.basis (Wreath n k) ℂ).constr ℂ fun ℱ' ↦
    ∑ ℱ : Wreath n k, (wreathMatrix n k ℱ ℱ' : ℂ) • MonoidAlgebra.single ℱ 1

theorem wreathOpℂ_coeff (n k : ℕ) [NeZero n] (v : MonoidAlgebra ℂ (Wreath n k))
    (ℱ : Wreath n k) :
    (wreathOpℂ n k v).coeff ℱ =
      ∑ ℱ' : Wreath n k, (wreathMatrix n k ℱ ℱ' : ℂ) * v.coeff ℱ' := by
  induction v using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy, mul_add,
      Finset.sum_add_distrib]
  | single ℱ' c =>
    have hsm : MonoidAlgebra.single ℱ' c =
        c • (MonoidAlgebra.basis (Wreath n k) ℂ ℱ') := by
      simp [MonoidAlgebra.basis_apply]
    rw [hsm, map_smul, wreathOpℂ, Module.Basis.constr_basis, MonoidAlgebra.coeff_smul_apply,
      MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, smul_eq_mul,
      Finset.sum_eq_single ℱ (fun _ _ h ↦ by simp [h]) (by simp),
      Finset.sum_eq_single ℱ' (fun _ _ h ↦ by simp [h]) (by simp)]
    simp [mul_comm]

theorem wreathOpℂ_equivariant (n k : ℕ) [NeZero n] (σ : Equiv.Perm (Fin n))
    (v : MonoidAlgebra ℂ (Wreath n k)) :
    wreathOpℂ n k (wreathRep n k σ v) = wreathRep n k σ (wreathOpℂ n k v) := by
  let π := permFinEquivZMod n σ
  ext ℱ
  rw [wreathOpℂ_coeff]
  have hrep : ∀ w : MonoidAlgebra ℂ (Wreath n k), ∀ 𝒢 : Wreath n k,
      (wreathRep n k σ w).coeff 𝒢 = w.coeff (π⁻¹ • 𝒢) := fun w 𝒢 ↦ by
    induction w using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single ℋ c =>
      rw [wreathRep_apply_single]
      change (MonoidAlgebra.single (π • ℋ) c).coeff 𝒢 =
        (MonoidAlgebra.single ℋ c).coeff (π⁻¹ • 𝒢)
      by_cases h : π • ℋ = 𝒢
      · subst h; simp
      · have h' : ℋ ≠ π⁻¹ • 𝒢 := fun heq ↦ h (by rw [heq, smul_inv_smul])
        simp [h, h']
  rw [hrep]
  simp_rw [hrep]
  rw [wreathOpℂ_coeff]
  refine Eq.trans ?_ (Equiv.sum_comp (MulAction.toPerm π⁻¹)
    (fun x ↦ (wreathMatrix n k (π⁻¹ • ℱ) x : ℂ) * v.coeff x))
  refine Finset.sum_congr rfl fun ℱ' _ ↦ ?_
  simp only [MulAction.toPerm_apply]
  congr 1
  have hm := wreathMatrix_smul π (π⁻¹ • ℱ) (π⁻¹ • ℱ')
  rw [smul_inv_smul, smul_inv_smul] at hm
  exact congrArg Complex.ofReal hm

theorem wreathOpℂ_eq_sum_wVecComplex {n k : ℕ} [NeZero n] (hk : k ≤ n)
    (v : MonoidAlgebra ℂ (Wreath n k)) :
    wreathOpℂ n k v =
      ∑ T : Johnson.Slice (ZMod n) k,
        (∑ ℱ : Wreath n k, star ((wVecComplex n k T).coeff ℱ) * v.coeff ℱ) •
          wVecComplex n k T := by
  ext ℱ
  rw [wreathOpℂ_coeff, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have hmat : ∀ ℱ' : Wreath n k,
      (wreathMatrix n k ℱ ℱ' : ℂ) =
        ∑ T : Johnson.Slice (ZMod n) k,
          (wVecComplex n k T).coeff ℱ * star ((wVecComplex n k T).coeff ℱ') := fun ℱ' ↦ by
    have hm := congrFun (congrFun (wreathMatrix_eq_sum_rankOneW hk) ℱ) ℱ'
    rw [Matrix.sum_apply] at hm
    have hc := congrArg Complex.ofReal hm
    push_cast at hc
    rw [hc]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [rankOneW_apply, wVec_apply, wVec_apply, wVecComplex_coeff, wVecComplex_coeff]
    by_cases h1 : T.1 ∈ ℱ.val <;> by_cases h2 : T.1 ∈ ℱ'.val <;> simp [h1, h2]
  simp_rw [hmat, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [MonoidAlgebra.coeff_smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ℱ' _ ↦ ?_
  ring

theorem wreathOpℂ_mem_W {n k : ℕ} [NeZero n] (hk : k ≤ n) (v : MonoidAlgebra ℂ (Wreath n k)) :
    wreathOpℂ n k v ∈ wreathSubmoduleW n k := by
  rw [wreathOpℂ_eq_sum_wVecComplex hk]
  refine Submodule.sum_mem _ fun T _ ↦ Submodule.smul_mem _ _ ?_
  rw [← range_phiMap]
  exact ⟨sliceBasisVec n k T, phiMap_apply_single n k T⟩

private noncomputable def innerComplex {n k : ℕ} [NeZero n]
    (u v : MonoidAlgebra ℂ (Wreath n k)) : ℂ :=
  ∑ ℱ : Wreath n k, star (u.coeff ℱ) * v.coeff ℱ

private lemma innerComplex_self_pos {n k : ℕ} [NeZero n]
    {v : MonoidAlgebra ℂ (Wreath n k)} (hv : v ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ innerComplex v v = (r : ℂ) := by
  refine ⟨∑ ℱ : Wreath n k, Complex.normSq (v.coeff ℱ), ?_, ?_⟩
  · by_contra hle
    have h0 : ∑ ℱ : Wreath n k, Complex.normSq (v.coeff ℱ) = 0 :=
      le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
    apply hv
    ext ℱ
    exact Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Complex.normSq_nonneg _).mp h0
        ℱ (Finset.mem_univ _))
  · simp only [innerComplex, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun ℱ _ ↦ ?_
    simpa [mul_comm] using Complex.mul_conj (v.coeff ℱ)

private lemma innerComplex_wreathOpℂ_eq {n k : ℕ} [NeZero n] (hk : k ≤ n)
    (v : MonoidAlgebra ℂ (Wreath n k)) :
    innerComplex v (wreathOpℂ n k v) =
      ∑ T : Johnson.Slice (ZMod n) k,
        (Complex.normSq (innerComplex (wVecComplex n k T) v) : ℂ) := by
  rw [innerComplex]
  simp_rw [wreathOpℂ_eq_sum_wVecComplex hk v, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    MonoidAlgebra.coeff_smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have h1 : ∑ ℱ : Wreath n k,
      star (v.coeff ℱ) * (innerComplex (wVecComplex n k T) v * (wVecComplex n k T).coeff ℱ) =
      innerComplex (wVecComplex n k T) v *
        star (innerComplex (wVecComplex n k T) v) := by
    calc
      ∑ ℱ : Wreath n k,
          star (v.coeff ℱ) * (innerComplex (wVecComplex n k T) v * (wVecComplex n k T).coeff ℱ)
          = innerComplex (wVecComplex n k T) v *
              ∑ ℱ : Wreath n k, star (v.coeff ℱ) * (wVecComplex n k T).coeff ℱ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ℱ _ ↦ by ring
      _ = innerComplex (wVecComplex n k T) v *
            star (∑ ℱ : Wreath n k, star ((wVecComplex n k T).coeff ℱ) * v.coeff ℱ) := by
            congr 1
            rw [star_sum]
            refine Finset.sum_congr rfl fun ℱ _ ↦ ?_
            rw [star_mul', star_star, mul_comm]
      _ = _ := rfl
  change ∑ ℱ : Wreath n k,
      star (v.coeff ℱ) * (innerComplex (wVecComplex n k T) v * (wVecComplex n k T).coeff ℱ) = _
  rw [h1]
  exact Complex.mul_conj _

theorem wreathOpℂ_posDef_on_W {n k : ℕ} [NeZero n] (hk : k ≤ n)
    {v : MonoidAlgebra ℂ (Wreath n k)} (hvW : v ∈ wreathSubmoduleW n k) (hv : v ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∑ ℱ : Wreath n k, star (v.coeff ℱ) * (wreathOpℂ n k v).coeff ℱ = (r : ℂ) := by
  change ∃ r : ℝ, 0 < r ∧ innerComplex v (wreathOpℂ n k v) = (r : ℂ)
  refine ⟨∑ T : Johnson.Slice (ZMod n) k,
    Complex.normSq (innerComplex (wVecComplex n k T) v), ?_, ?_⟩
  · by_contra hle
    have h0 : ∑ T : Johnson.Slice (ZMod n) k,
        Complex.normSq (innerComplex (wVecComplex n k T) v) = 0 :=
      le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
    have hall : ∀ T : Johnson.Slice (ZMod n) k, innerComplex (wVecComplex n k T) v = 0 :=
      fun T ↦ Complex.normSq_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Complex.normSq_nonneg _).mp h0
          T (Finset.mem_univ _))
    rw [← range_phiMap] at hvW
    obtain ⟨u, rfl⟩ := hvW
    have hphi_sum : phiMap n k u =
        ∑ T : Johnson.Slice (ZMod n) k, u.coeff T • wVecComplex n k T := by
      have hu : u = ∑ T : Johnson.Slice (ZMod n) k, u.coeff T • sliceBasisVec n k T := by
        ext T
        rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single T]
        · simp [sliceBasisVec_def]
        · intro A _ hA; simp [sliceBasisVec_def, hA]
        · simp
      conv_lhs => rw [hu]
      rw [map_sum]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [map_smul, phiMap_apply_single]
    let c : Johnson.Slice (ZMod n) k → ℂ := fun T ↦ u.coeff T
    have hself0 : innerComplex (phiMap n k u) (phiMap n k u) = 0 := by
      rw [hphi_sum, innerComplex]
      simp_rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_smul_apply,
        smul_eq_mul, star_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun S _ ↦ ?_
      have hterm : (∑ x : Wreath n k,
          star (c S * (wVecComplex n k S).coeff x) *
            (∑ S' : Johnson.Slice (ZMod n) k, c S' * (wVecComplex n k S').coeff x)) =
          star (c S) * innerComplex (wVecComplex n k S) (phiMap n k u) := by
        rw [innerComplex, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [hphi_sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
        simp [c, star_mul', mul_assoc, smul_eq_mul]
      rw [hterm, hall S, mul_zero]
    obtain ⟨r, hr, hr_eq⟩ := innerComplex_self_pos hv
    rw [hself0] at hr_eq
    exact hr.ne' (Complex.ofReal_eq_zero.mp hr_eq.symm)
  · simpa [Complex.ofReal_sum] using innerComplex_wreathOpℂ_eq hk v

theorem disjoint_ker_wreathOpℂ_W {n k : ℕ} [NeZero n] (hk : k ≤ n) :
    Disjoint (LinearMap.ker (wreathOpℂ n k)) (wreathSubmoduleW n k) := by
  rw [Submodule.disjoint_def]
  intro v hker hvW
  by_contra hnz
  obtain ⟨r, hr, hr_eq⟩ := wreathOpℂ_posDef_on_W hk hvW hnz
  rw [LinearMap.mem_ker.mp hker] at hr_eq
  simp only [MonoidAlgebra.coeff_zero, Finsupp.zero_apply, mul_zero,
    Finset.sum_const_zero] at hr_eq
  exact hr.ne' (Complex.ofReal_eq_zero.mp hr_eq.symm)

theorem range_wreathOpℂ_eq_W {n k : ℕ} [NeZero n] (hk : k ≤ n) :
    LinearMap.range (wreathOpℂ n k) = wreathSubmoduleW n k := by
  refine Submodule.eq_of_le_of_finrank_eq (by rintro _ ⟨v, rfl⟩; exact wreathOpℂ_mem_W hk v) ?_
  have hinj : Function.Injective ((wreathOpℂ n k).domRestrict (wreathSubmoduleW n k)) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨v, hvW⟩ hv0
    have hkmem : v ∈ LinearMap.ker (wreathOpℂ n k) := LinearMap.mem_ker.mpr hv0
    exact Subtype.ext (Submodule.disjoint_def.mp (disjoint_ker_wreathOpℂ_W hk) v hkmem hvW)
  have hle : Module.finrank ℂ (wreathSubmoduleW n k) ≤
      Module.finrank ℂ (LinearMap.range (wreathOpℂ n k)) := by
    rw [← LinearMap.finrank_range_of_inj hinj]
    exact Submodule.finrank_mono fun _ ⟨⟨v, _⟩, hv⟩ ↦ ⟨v, hv⟩
  exact (le_antisymm hle
    (Submodule.finrank_mono (by rintro _ ⟨v, rfl⟩; exact wreathOpℂ_mem_W hk v))).symm

theorem sup_ker_wreathOpℂ_W {n k : ℕ} [NeZero n] (hk : k ≤ n) :
    LinearMap.ker (wreathOpℂ n k) ⊔ wreathSubmoduleW n k = ⊤ := by
  refine Submodule.eq_top_of_finrank_eq ?_
  have hdisj := disjoint_ker_wreathOpℂ_W (n := n) hk
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.ker (wreathOpℂ n k)) (wreathSubmoduleW n k)
  rw [hdisj.eq_bot, finrank_bot, add_zero] at hsum
  have hrk := LinearMap.finrank_range_add_finrank_ker (wreathOpℂ n k)
  rw [range_wreathOpℂ_eq_W hk] at hrk
  linarith

theorem wreathOpℂ_mem_wreathEigenspace {n i k : ℕ} [NeZero n] (hik : i ≤ k) (hk : 2 * k ≤ n)
    {v : MonoidAlgebra ℂ (Wreath n k)} (hv : v ∈ wreathEigenspace n i k hik hk) :
    wreathOpℂ n k v ∈ wreathEigenspace n i k hik hk := by
  have _ := natCast_factorial_neZero n
  rw [wreathEigenspace_eq_inf_spechtIsotypic] at hv ⊢
  refine ⟨wreathOpℂ_mem_W (by omega) v, ?_⟩
  let μ := Nat.Partition.twoRow n i (by omega)
  have hv2 : v ∈ TauCeti.spechtIsotypicComponent (wreathRep n k) μ := hv.2
  rw [TauCeti.mem_spechtIsotypicComponent_iff] at hv2
  change (wreathOpℂ n k) v ∈ TauCeti.spechtIsotypicComponent (wreathRep n k) μ
  rw [TauCeti.mem_spechtIsotypicComponent_iff]
  have hcomm : ∀ r : MonoidAlgebra ℂ (Equiv.Perm (Fin n)), ∀ x,
      wreathOpℂ n k ((wreathRep n k).asAlgebraHom r x) =
        (wreathRep n k).asAlgebraHom r (wreathOpℂ n k x) := fun r x ↦ by
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp [map_add, ha, hb]
    | single σ c =>
      simp only [Representation.asAlgebraHom_single, LinearMap.smul_apply, map_smul,
        wreathOpℂ_equivariant]
  rw [← hcomm, hv2]

private lemma exists_pos_eig_on_wreathEigenspace {n i k : ℕ} [NeZero n] (hk1 : 1 ≤ k)
    (h2k : 2 * k < n) (hik : i ≤ k) (hi1 : i ≠ 1) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ v ∈ wreathEigenspace n i k hik h2k.le,
      wreathOpℂ n k v = (lam : ℂ) • v := by
  let E := wreathEigenspaceSubrep n i k hik h2k.le
  have hIrr := isIrreducible_wreathEigenspaceSubrep hk1 h2k hik hi1
  let f : E.toSubmodule →ₗ[ℂ] E.toSubmodule :=
    (wreathOpℂ n k).restrict fun _ hv ↦ wreathOpℂ_mem_wreathEigenspace hik h2k.le hv
  have hf : ∀ σ v, f (E.toRepresentation σ v) = E.toRepresentation σ (f v) := fun σ ⟨v, hv⟩ ↦
    Subtype.ext (wreathOpℂ_equivariant n k σ v)
  obtain ⟨c, hc⟩ := hIrr.exists_forall_apply_eq_smul f hf
  have hne : E.toSubmodule ≠ ⊥ := by
    have hpos := hIrr.finrank_pos
    intro hbot
    rw [hbot, finrank_bot] at hpos
    exact Nat.lt_irrefl 0 hpos
  obtain ⟨v₀, hv₀E, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hv₀W : v₀ ∈ wreathSubmoduleW n k := by
    change v₀ ∈ wreathEigenspace n i k hik h2k.le at hv₀E
    rw [wreathEigenspace_eq_inf_spechtIsotypic] at hv₀E
    exact hv₀E.1
  obtain ⟨r, hr, hr_eq⟩ := wreathOpℂ_posDef_on_W (by omega) hv₀W hv₀_ne
  obtain ⟨s, hs, hs_eq⟩ := innerComplex_self_pos hv₀_ne
  have hfv : wreathOpℂ n k v₀ = c • v₀ := Subtype.ext_iff.mp (hc ⟨v₀, hv₀E⟩)
  have hce : c * (s : ℂ) = (r : ℂ) := by
    calc
      c * (s : ℂ) = c * innerComplex v₀ v₀ := by rw [hs_eq]
      _ = innerComplex v₀ (c • v₀) := by
          simp only [innerComplex, MonoidAlgebra.coeff_smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ℱ _ ↦ by ring
      _ = innerComplex v₀ (wreathOpℂ n k v₀) := by rw [← hfv]
      _ = (r : ℂ) := by change innerComplex v₀ (wreathOpℂ n k v₀) = (r : ℂ) at hr_eq; exact hr_eq
  have hc_real : c = ((r / s : ℝ) : ℂ) := by
    have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    push_cast
    exact eq_div_of_mul_eq hs0 hce
  refine ⟨r / s, div_pos hr hs, fun v hv ↦ ?_⟩
  have h : wreathOpℂ n k v = c • v := Subtype.ext_iff.mp (hc ⟨v, hv⟩)
  rwa [hc_real] at h

/-- The positive eigenvalue `λ_l` (`l = 0` for paper `λ₁`, `2 ≤ l ≤ k` for paper `λ_l`) of `M(n, k)`
on `E_l` (`main.tex:409-413`). -/
noncomputable def wreathEigenvalue (n i k : ℕ) [NeZero n] : ℝ :=
  if h : 1 ≤ k ∧ 2 * k < n ∧ i ≤ k ∧ i ≠ 1 then
    Classical.choose (exists_pos_eig_on_wreathEigenspace h.1 h.2.1 h.2.2.1 h.2.2.2)
  else 0

theorem wreathEigenvalue_pos {n i k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (h2k : 2 * k < n)
    (hik : i ≤ k) (hi1 : i ≠ 1) : 0 < wreathEigenvalue n i k := by
  have h : 1 ≤ k ∧ 2 * k < n ∧ i ≤ k ∧ i ≠ 1 := ⟨hk1, h2k, hik, hi1⟩
  rw [wreathEigenvalue, dite_eq_left h]
  exact (Classical.choose_spec (exists_pos_eig_on_wreathEigenspace hk1 h2k hik hi1)).1

theorem wreathOpℂ_eq_smul_wreathEigenvalue {n i k : ℕ} [NeZero n] (hk1 : 1 ≤ k)
    (h2k : 2 * k < n) (hik : i ≤ k) (hi1 : i ≠ 1) {v : MonoidAlgebra ℂ (Wreath n k)}
    (hv : v ∈ wreathEigenspace n i k hik h2k.le) :
    wreathOpℂ n k v = (wreathEigenvalue n i k : ℂ) • v := by
  have h : 1 ≤ k ∧ 2 * k < n ∧ i ≤ k ∧ i ≠ 1 := ⟨hk1, h2k, hik, hi1⟩
  rw [wreathEigenvalue, dite_eq_left h]
  exact (Classical.choose_spec (exists_pos_eig_on_wreathEigenspace hk1 h2k hik hi1)).2 v hv

theorem wreathEigenvalue_zero_eq_rowSum {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (h2k : 2 * k < n) :
    wreathEigenvalue n 0 k = ∑ ℱ' : Wreath n k, wreathMatrix n k (wreathId n k) ℱ' := by
  have hone : allOnesComplex n k ∈ wreathEigenspace n 0 k (Nat.zero_le k) h2k.le := by
    rw [wreathEigenspace_zero_eq_span_allOnes hk1 h2k]
    exact Submodule.subset_span rfl
  have heig := wreathOpℂ_eq_smul_wreathEigenvalue hk1 h2k (Nat.zero_le k) (by decide) hone
  have hact : wreathOpℂ n k (allOnesComplex n k) =
      ((∑ ℱ' : Wreath n k, wreathMatrix n k (wreathId n k) ℱ' : ℝ) : ℂ) •
        allOnesComplex n k := by
    ext ℱ
    rw [wreathOpℂ_coeff, MonoidAlgebra.coeff_smul_apply, smul_eq_mul, allOnesComplex_coeff,
      mul_one]
    simp_rw [allOnesComplex_coeff, mul_one]
    rw [← Complex.ofReal_sum, ← wreathMatrix_rowSum_const n k ℱ]
  have hc := congrArg (fun v : MonoidAlgebra ℂ (Wreath n k) ↦ v.coeff (wreathId n k))
    (hact.symm.trans heig)
  simp only [MonoidAlgebra.coeff_smul_apply, smul_eq_mul, allOnesComplex_coeff, mul_one] at hc
  exact Complex.ofReal_inj.mp hc.symm

theorem wreathEigenvalue_zero_eq_eigenvalues₀ {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k)
    (h2k : 2 * k < n) :
    wreathEigenvalue n 0 k =
      (wreathMatrix_isSymm n k).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  rw [wreathEigenvalue_zero_eq_rowSum hk1 h2k]
  exact (eigenvalues₀_zero_eq_of_nonneg_rowSum (wreathMatrix_isSymm n k)
    (wreathMatrix_nonneg n k) (wreathMatrix_rowSum_const n k)).symm

theorem wreathEigenvalue_zero_int {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (h2k : 2 * k < n) :
    ∃ m : ℕ, wreathEigenvalue n 0 k = m := by
  refine ⟨∑ ℱ' : Wreath n k, #((wreathId n k).val ∩ ℱ'.val), ?_⟩
  rw [wreathEigenvalue_zero_eq_rowSum hk1 h2k]
  simp only [wreathMatrix_apply, Nat.cast_sum]

end Papers.arxiv_2501_07269
