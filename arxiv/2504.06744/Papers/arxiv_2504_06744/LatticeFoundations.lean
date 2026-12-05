module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marija Mikic, Mihajlo Srbakoski, Strahinja
   Praska, "More Efficient Stealth Address Protocol", arXiv:2504.06744,
   https://arxiv.org/abs/2504.06744. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.LWE.Module
public import CslibFrontier.Crypto.Computational.Lattice.ShortestVector
public import CslibFrontier.Crypto.Computational.SIS.Ell2
public import CslibFrontier.Crypto.Computational.SIS.Polynomial
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.RingTheory.Ideal.Defs
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order

/-!
# Section 3: Lattice-based Cryptography and Module-LWE Foundations

This module formalizes the mathematical notation, definitions, and structural properties of
Section 3 of Marija Mikić, Mihajlo Srbakoski, and Strahinja Praška,
*More Efficient Stealth Address Protocol* (`arXiv:2504.06744`,
`main.tex`, lines 73–160), built directly on canonical `Mathlib`
and `CslibFrontier` carriers:

- **§3.1 Polynomial rings** (`main.tex:81-82`): `PolyRing n` for `R = ℤ[x]/(x^n + 1)` and
  `PolyRingMod q n` for `R_q = ℤ_q[x]/(x^n + 1)`, linked to `AdjoinRoot (X ^ n + 1)` via
  `Cslib.Crypto.negacyclicEquiv`.
- **Definition 1** (`main.tex:86-95`): `basisLattice` and `IsLatticeBasis`, proving `n ≤ m`,
  exact integral-combination membership, and discreteness (`basisLattice_discreteTopology`,
  matching the discrete additive subgroup characterization at `main.tex:97`).
- **Definition 2** (`main.tex:101-104`): `RingIdeal`, ideal closure characterization, coefficient
  embedding `coeffEmbedding`, and discrete ideal lattices `idealLattice`.
- **Definitions 3–4** (`main.tex:110-118`): `IsSVPSolution` and `IsApproxSVPSolution` on
  `Cslib.Crypto.SVP.IsSolution`, with existence of shortest vectors and monotonicity.
- **Definition 5** (`main.tex:122-127`): `IsSISSolution` on `Cslib.Crypto.SIS.IsEll2Solution`,
  column-combination equivalence, and existence (`Cslib.Crypto.SIS.exists_isEll2Solution`).
- **Definitions 6–8** (`main.tex:146-157`): `mlweSingleSample` (`A_{s, χ}`), `searchMLWEExperiment`
  and `searchMLWEAdvantage` (`Search-MLWE`), and `DecisionMLWE` (`Decision-MLWE` via
  `Cslib.Crypto.DecisionModuleLWE`), plus the equivalence between `m` i.i.d. single samples and
  `Cslib.Crypto.ModuleLWE.sampleLaw`, and exact information-theoretic bounds for `Search-MLWE`.
-/

public section

namespace Papers.arxiv_2504_06744

open Cslib Cslib.Crypto Probability
open scoped _root_.Matrix NNReal

/-! ### §3.1 Polynomial Rings, Lattices, Ideals, SVP, and SIS -/

/-- The polynomial quotient ring `R = ℤ[x] / (x^n + 1)` represented in coefficient form
(`main.tex:81`). -/
abbrev PolyRing (n : ℕ) : Type :=
  Negacyclic ℤ n

/-- The modular polynomial quotient ring `R_q = ℤ_q[x] / (x^n + 1)` represented in coefficient
form (`main.tex:81`). -/
abbrev PolyRingMod (q n : ℕ) : Type :=
  Negacyclic (ZMod q) n

/-- Predicate that a degree `n` is a power of two (`n = 2^l`, `main.tex:81`). -/
def IsPowerOfTwo (n : ℕ) : Prop :=
  ∃ l : ℕ, n = 2 ^ l

/-- Every power `2 ^ l` satisfies `IsPowerOfTwo` (`main.tex:81`). -/
theorem isPowerOfTwo_two_pow (l : ℕ) : IsPowerOfTwo (2 ^ l) :=
  ⟨l, rfl⟩

/-- Every power of two is nonzero, discharging the degree hypothesis of `polyRingEquiv` and
`polyRingModEquiv` (`main.tex:81`). -/
theorem isPowerOfTwo_ne_zero {n : ℕ} (h : IsPowerOfTwo n) : n ≠ 0 := by
  rcases h with ⟨l, rfl⟩
  exact Nat.ne_of_gt (Nat.two_pow_pos l)

/-- Identification of `PolyRing n` with the polynomial quotient `ℤ[X] / (X^n + 1)` for `n ≠ 0`
(`main.tex:81`). -/
noncomputable def polyRingEquiv {n : ℕ} (hn : n ≠ 0) :
    PolyRing n ≃ₐ[ℤ] AdjoinRoot ((Polynomial.X : Polynomial ℤ) ^ n + 1) :=
  negacyclicEquiv hn

/-- Identification of `PolyRingMod q n` with `ℤ_q[X] / (X^n + 1)` for `n ≠ 0` and nontrivial
`ZMod q` (`main.tex:81`). -/
noncomputable def polyRingModEquiv {q n : ℕ} [Nontrivial (ZMod q)] (hn : n ≠ 0) :
    PolyRingMod q n ≃ₐ[ZMod q] AdjoinRoot ((Polynomial.X : Polynomial (ZMod q)) ^ n + 1) :=
  negacyclicEquiv hn

/-- A lattice basis in `ℝ^m` of rank `n`: a sequence of `n` linearly independent vectors over `ℝ`
(Definition 1, `main.tex:86-95`). -/
def IsLatticeBasis {m n : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin m)) : Prop :=
  LinearIndependent ℝ b

/-- Characterization of `IsLatticeBasis` as `ℝ`-linear independence. -/
theorem isLatticeBasis_iff {m n : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin m)) :
    IsLatticeBasis b ↔ LinearIndependent ℝ b := by
  rfl

/-- The lattice `ℒ(b₁, …, bₙ)` generated by a tuple of vectors `b` in `ℝ^m` as the `ℤ`-submodule
of all integral linear combinations (Definition 1, `main.tex:86-95`). -/
@[expose] def basisLattice {m n : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin m)) :
    Submodule ℤ (EuclideanSpace ℝ (Fin m)) :=
  Submodule.span ℤ (Set.range b)

/-- A lattice basis of rank `n` in `ℝ^m` necessarily satisfies `n ≤ m` (Definition 1,
`main.tex:94`). -/
theorem rank_le_dim_of_isLatticeBasis {m n : ℕ} {b : Fin n → EuclideanSpace ℝ (Fin m)}
    (hb : IsLatticeBasis b) : n ≤ m := by
  have h := hb.fintype_card_le_finrank
  simpa [Fintype.card_fin, finrank_euclideanSpace_fin] using h

/-- Membership in `basisLattice b` is equivalent to being an integral linear combination
`∑ i, x i • b i` with `x : Fin n → ℤ` (Definition 1, `main.tex:88-93`). -/
theorem mem_basisLattice_iff {m n : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin m)) :
    v ∈ basisLattice b ↔ ∃ x : Fin n → ℤ, v = ∑ i : Fin n, x i • b i := by
  constructor
  · intro hv
    rw [basisLattice, Submodule.mem_span_range_iff_exists_fun] at hv
    obtain ⟨x, rfl⟩ := hv
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    rw [basisLattice, Submodule.mem_span_range_iff_exists_fun]
    exact ⟨x, rfl⟩

/-- Every lattice generated by linearly independent vectors in `ℝ^m` is a discrete additive
subgroup of `ℝ^m` (`main.tex:97`). -/
theorem basisLattice_discreteTopology {m n : ℕ} {b : Fin n → EuclideanSpace ℝ (Fin m)}
    (hb : IsLatticeBasis b) : DiscreteTopology (basisLattice b) := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := Submodule.span ℝ (Set.range b)
  let B : Module.Basis (Fin n) ℝ S := Module.Basis.span hb
  let L_S : Submodule ℤ S := Submodule.span ℤ (Set.range B)
  have : DiscreteTopology L_S := inferInstance
  have hmemS : ∀ v : basisLattice b, (v : EuclideanSpace ℝ (Fin m)) ∈ S := fun v => by
    obtain ⟨x, hx⟩ := (mem_basisLattice_iff b v.1).mp v.2
    rw [hx]
    refine Submodule.sum_mem S fun i _ => ?_
    have hbi : b i ∈ S := Submodule.subset_span (Set.mem_range_self i)
    rw [← Int.cast_smul_eq_zsmul ℝ (x i) (b i)]
    exact S.smul_mem (x i : ℝ) hbi
  let f : basisLattice b → L_S := fun v =>
    ⟨⟨v.1, hmemS v⟩, by
      obtain ⟨x, hx⟩ := (mem_basisLattice_iff b v.1).mp v.2
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨x, Subtype.ext ?_⟩
      have hval : (S.subtype (∑ i : Fin n, x i • B i)) = ∑ i : Fin n, x i • b i := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_zsmul]
        exact congrArg (fun z : S => x i • (z : EuclideanSpace ℝ (Fin m)))
          (Module.Basis.span_apply hb i)
      exact hval.trans hx.symm⟩
  have hf_inj : Function.Injective f := by
    intro u v huv
    exact Subtype.ext (congrArg (fun z : L_S => (z.1 : EuclideanSpace ℝ (Fin m))) huv)
  have hf_cont : Continuous f :=
    Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _
  exact DiscreteTopology.of_continuous_injective hf_cont hf_inj

/-- An ideal of a commutative ring `R` (Definition 2, `main.tex:101-102`). -/
abbrev RingIdeal (R : Type*) [CommRing R] : Type _ :=
  Ideal R

/-- Characterization of an ideal `I` of a commutative ring `R`: it is closed under addition,
contains `0`, is closed under negation, and satisfies `v * r ∈ I` for all `v ∈ I` and `r ∈ R`
(Definition 2, `main.tex:101-102`). -/
theorem ringIdeal_closure_properties {R : Type*} [CommRing R] (I : RingIdeal R) :
    (0 : R) ∈ I ∧ (∀ u ∈ I, ∀ v ∈ I, u + v ∈ I) ∧ (∀ u ∈ I, -u ∈ I) ∧
      (∀ v ∈ I, ∀ r : R, v * r ∈ I) :=
  ⟨I.zero_mem, fun _ hu _ hv => I.add_mem hu hv, fun _ hu => I.neg_mem hu,
    fun _ hv r => I.mul_mem_right r hv⟩

/-- The coefficient embedding of `R = ℤ[x]/(x^n + 1)` into `ℝ^n` (`main.tex:104`). -/
def coeffEmbedding (n : ℕ) : PolyRing n →ₗ[ℤ] EuclideanSpace ℝ (Fin n) :=
  ({ toFun := fun v => WithLp.toLp 2 fun i => (v i : ℝ)
     map_add' := fun u v => by
       ext i
       simp
     map_smul' := fun c v => by
       ext i
       simp } : (Fin n → ℤ) →ₗ[ℤ] EuclideanSpace ℝ (Fin n)).comp
    (Negacyclic.coeffsLinearEquiv ℤ : PolyRing n ≃ₗ[ℤ] (Fin n → ℤ)).toLinearMap

/-- Evaluation of the coefficient embedding at coordinate `i`. -/
theorem coeffEmbedding_apply {n : ℕ} (p : PolyRing n) (i : Fin n) :
    coeffEmbedding n p i = (p.coeffs i : ℝ) := by
  rfl

/-- The coefficient embedding is injective. -/
theorem coeffEmbedding_injective (n : ℕ) : Function.Injective (coeffEmbedding n) := by
  intro p q h
  ext i
  have hi : (p.coeffs i : ℝ) = (q.coeffs i : ℝ) := by
    have := congrFun (congrArg WithLp.ofLp h) i
    simpa [coeffEmbedding_apply] using this
  exact_mod_cast hi

/-- The ideal lattice associated with an ideal `I` of `R = ℤ[x]/(x^n + 1)` via the coefficient
embedding into `ℝ^n` (`main.tex:104`). -/
def idealLattice {n : ℕ} (I : Ideal (PolyRing n)) : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.map (coeffEmbedding n) (I.restrictScalars ℤ)

/-- Membership in `idealLattice I`. -/
theorem mem_idealLattice_iff {n : ℕ} (I : Ideal (PolyRing n)) (v : EuclideanSpace ℝ (Fin n)) :
    v ∈ idealLattice I ↔ ∃ p ∈ I, coeffEmbedding n p = v :=
  Iff.rfl

/-- Every ideal lattice of `ℤ[x]/(x^n + 1)` lies inside the integer grid `ℤ^n ⊆ ℝ^n` and is
therefore a discrete additive subgroup of `ℝ^n` (`main.tex:97, 104`). -/
theorem idealLattice_discreteTopology {n : ℕ} (I : Ideal (PolyRing n)) :
    DiscreteTopology (idealLattice I) := by
  let b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let Zgrid : Submodule ℤ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℤ (Set.range b)
  have : DiscreteTopology Zgrid := inferInstance
  have hle : idealLattice I ≤ Zgrid := by
    rintro v ⟨p, -, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨p.coeffs, ?_⟩
    ext i
    simp only [b, coeffEmbedding_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply]
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single i]
    · rw [← Int.cast_smul_eq_zsmul ℝ]
      simp [EuclideanSpace.single]
    · intro c _ hci
      rw [← Int.cast_smul_eq_zsmul ℝ]
      simp [EuclideanSpace.single, hci.symm]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  let f : idealLattice I → Zgrid := fun v => ⟨v.1, hle v.2⟩
  have hf_inj : Function.Injective f := fun _ _ h =>
    Subtype.ext (congrArg (fun z : Zgrid => (z : EuclideanSpace ℝ (Fin n))) h)
  have hf_cont : Continuous f := Continuous.subtype_mk continuous_subtype_val _
  exact DiscreteTopology.of_continuous_injective hf_cont hf_inj

/-- Exact Shortest Vector Problem (`SVP`) solution predicate: a nonzero vector `v ∈ L` achieving
the minimum nonzero Euclidean norm (Definition 3, `main.tex:110-112`). -/
abbrev IsSVPSolution {m : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin m))) (v : EuclideanSpace ℝ (Fin m)) : Prop :=
  SVP.IsSolution 1 L v

/-- Characterization of an exact SVP solution: `v ∈ L`, `v ≠ 0`, and `‖v‖ = λ₁(L)`
(Definition 3, `main.tex:111`). -/
theorem isSVPSolution_iff_norm_eq_minimum {m : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin m))) (v : EuclideanSpace ℝ (Fin m)) :
    IsSVPSolution L v ↔ v ∈ L ∧ v ≠ 0 ∧ ‖v‖ = ZLattice.minimum L := by
  constructor
  · intro hv
    refine ⟨hv.mem, hv.ne_zero, le_antisymm ?_ (ZLattice.minimum_le_norm hv.mem hv.ne_zero)⟩
    simpa [one_mul] using hv.norm_le
  · rintro ⟨hmem, hne, hnorm⟩
    exact ⟨hmem, hne, by simp [hnorm]⟩

/-- Every nonzero discrete lattice in `ℝ^m` admits a shortest nonzero vector (Definition 3,
`main.tex:110-112`). -/
theorem exists_isSVPSolution {m : ℕ} {L : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    [DiscreteTopology L] (hL : L ≠ ⊥) : ∃ v, IsSVPSolution L v :=
  SVP.exists_isSolution_one hL

/-- Approximate Shortest Vector Problem (`SVP_γ`) solution predicate for a lattice in `ℝ^n` with
approximation factor `γ : ℕ → ℝ` (Definition 4, `main.tex:116-118`). -/
abbrev IsApproxSVPSolution {n : ℕ} (γ : ℕ → ℝ)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n)) : Prop :=
  SVP.IsSolution (γ n) L v

/-- For `γ n ≥ 1`, every exact SVP solution is an `SVP_γ` solution (Definition 4,
`main.tex:114-118`). -/
theorem isApproxSVPSolution_of_isSVPSolution {n : ℕ} {γ : ℕ → ℝ} (hγ : 1 ≤ γ n)
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))} {v : EuclideanSpace ℝ (Fin n)}
    (hv : IsSVPSolution L v) : IsApproxSVPSolution γ L v :=
  hv.mono hγ

/-- Short Integer Solution (`SIS_{n,q,β,m}`) solution predicate in the Euclidean norm: a nonzero
vector `z ∈ ℤ^m` with `‖z‖₂ ≤ β` and `A z = 0 ∈ ℤ_q^n` (Definition 5, `main.tex:122-127`). -/
abbrev IsSISSolution {n q m : ℕ}
    (A : Matrix (Fin n) (Fin m) (ZMod q)) (β : ℝ) (z : Fin m → ℤ) : Prop :=
  SIS.IsEll2Solution A β z

/-- Explicit column-combination characterization of `SIS_{n,q,β,m}`: `z ≠ 0`, `‖z‖₂ ≤ β`, and
`∑ i, z_i • a_i = 0` in `ℤ_q^n` where `a_i` is the `i`-th column of `A`
(Definition 5, `main.tex:123-126`). -/
theorem isSISSolution_iff_column_sum {n q m : ℕ}
    (A : Matrix (Fin n) (Fin m) (ZMod q)) (β : ℝ) (z : Fin m → ℤ) :
    IsSISSolution A β z ↔
      z ≠ 0 ∧ ‖WithLp.toLp 2 (fun i => (z i : ℝ))‖ ≤ β ∧
        (∑ i : Fin m, (z i : ZMod q) • fun r : Fin n => A r i) = 0 := by
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  change (A *ᵥ (Int.cast ∘ z) = 0) ↔ _
  constructor <;> intro h <;> ext r
  · have hr := congrFun h r
    simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using hr
  · have hr := congrFun h r
    simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using hr

/-- Existence of a Short Integer Solution whenever `β ≥ √m · q^{n/m}` (via
`Cslib.Crypto.SIS.exists_isEll2Solution`). -/
theorem exists_isSISSolution {n q m : ℕ} [NeZero q] (hm : 0 < m)
    (A : Matrix (Fin n) (Fin m) (ZMod q)) {β : ℝ}
    (hβ : Real.sqrt m * (q : ℝ) ^ ((n : ℝ) / m) ≤ β) :
    ∃ z : Fin m → ℤ, IsSISSolution A β z :=
  SIS.exists_isEll2Solution hm A hβ

/-! ### §3.3 Module-LWE Distribution, Search-MLWE, and Decision-MLWE -/

/-- A single sample `(a, ⟨s, a⟩ + e)` from the Module-LWE distribution `A_{s, χ}` over
`R_q^k × R_q` (Definition 6, `main.tex:146-148`). -/
noncomputable def mlweSingleSample {k n q : ℕ} [NeZero q]
    (s : Fin k → Fin n → ZMod q) (χ : PMF (Fin n → ZMod q)) :
    PMF ((Fin k → Fin n → ZMod q) × (Fin n → ZMod q)) :=
  (PMF.uniformOfFintype (Fin k → Fin n → ZMod q)).bind fun a =>
    χ.map fun e => (a, innerPoly s a + e)

/-- Pointwise evaluation of a single Module-LWE sample probability. -/
theorem mlweSingleSample_apply {k n q : ℕ} [NeZero q]
    (s : Fin k → Fin n → ZMod q) (χ : PMF (Fin n → ZMod q))
    (p : (Fin k → Fin n → ZMod q) × (Fin n → ZMod q)) :
    mlweSingleSample s χ p =
      (PMF.uniformOfFintype (Fin k → Fin n → ZMod q)) p.1 * χ (p.2 - innerPoly s p.1) := by
  simp only [mlweSingleSample, PMF.bind_apply, PMF.map_apply]
  rw [tsum_eq_single p.1]
  · congr 1
    rw [tsum_eq_single (p.2 - innerPoly s p.1)]
    · have hp : p = (p.1, innerPoly s p.1 + (p.2 - innerPoly s p.1)) :=
        Prod.ext rfl (add_sub_cancel _ _).symm
      split_ifs
      rfl
    · intro e he
      split_ifs with heq
      · exfalso
        apply he
        have h2 := congrArg Prod.snd heq
        simpa [eq_sub_iff_add_eq'] using h2.symm
      · rfl
  · intro a ha
    refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun e => ?_)
    split_ifs with heq
    · exact absurd (congrArg Prod.fst heq).symm ha
    · rfl

/-- `m` independent samples from `A_{s, χ}`, packaged as a matrix `A ∈ R_q^{m × k}` (whose `i`-th
row is `a_i`) and a vector `b ∈ R_q^m` (`b_i = ⟨s, a_i⟩ + e_i`), equals the matrix-form
Module-LWE sample law conditioned on `s` (bridging Definition 6 to `Cslib.Crypto.ModuleLWE`). -/
theorem mlweIndependentSamples_eq_matrixLaw {m k n q : ℕ} [NeZero q]
    (s : Fin k → Fin n → ZMod q) (χ : PMF (Fin n → ZMod q)) :
    (PMF.pi fun _ : Fin m => mlweSingleSample s χ).map
        (fun samples => (Matrix.of fun i => (samples i).1, fun i => (samples i).2)) =
      (PMF.uniformOfFintype (Matrix (Fin m) (Fin k) (Fin n → ZMod q))).bind fun A =>
        (PMF.pi fun _ : Fin m => χ).map fun e => (A, ModuleLWE.sample A s e) := by
  ext ⟨A, b⟩
  have hlhs :
      ((PMF.pi fun _ : Fin m => mlweSingleSample s χ).map
          (fun samples => (Matrix.of fun i => (samples i).1, fun i => (samples i).2))) (A, b) =
        ∏ i : Fin m, (PMF.uniformOfFintype (Fin k → Fin n → ZMod q)) (fun j => A i j) *
          χ (b i - innerPoly s (fun j => A i j)) := by
    rw [PMF.map_apply]
    rw [tsum_eq_single (fun i : Fin m => ((fun j => A i j), b i))]
    · have hpair : (A, b) = (Matrix.of (fun i : Fin m => (fun j => A i j)), b) :=
        Prod.ext rfl rfl
      simp only [hpair, ↓reduceIte, PMF.pi_apply]
      refine Finset.prod_congr rfl fun i _ => mlweSingleSample_apply s χ (fun j => A i j, b i)
    · intro samples hne
      have hpair_ne : (A, b) ≠ (Matrix.of fun i => (samples i).1, fun i => (samples i).2) := by
        intro heq
        apply hne
        funext i
        have h1 : (fun j => A i j) = (samples i).1 := by
          funext j
          exact congrFun (congrFun (congrArg Prod.fst heq) i) j
        have h2 : b i = (samples i).2 := congrFun (congrArg Prod.snd heq) i
        exact Prod.ext h1.symm h2.symm
      simp only [hpair_ne, ↓reduceIte]
  have hrhs :
      ((PMF.uniformOfFintype (Matrix (Fin m) (Fin k) (Fin n → ZMod q))).bind fun M =>
          (PMF.pi fun _ : Fin m => χ).map fun e => (M, ModuleLWE.sample M s e)) (A, b) =
        (PMF.uniformOfFintype (Matrix (Fin m) (Fin k) (Fin n → ZMod q))) A *
          ∏ i : Fin m, χ (b i - innerPoly s (fun j => A i j)) := by
    simp only [PMF.bind_apply, PMF.map_apply]
    rw [tsum_eq_single A]
    · congr 1
      rw [tsum_eq_single (fun i : Fin m => b i - innerPoly s (fun j => A i j))]
      · have hsample : ModuleLWE.sample A s (fun i => b i - innerPoly s (fun j => A i j)) = b := by
          funext i
          simp only [ModuleLWE.sample, moduleSISMap, Pi.add_apply]
          change innerPoly (fun j => A i j) s + (b i - innerPoly s (fun j => A i j)) = b i
          rw [innerPoly_comm (fun j => A i j) s, add_sub_cancel]
        have hpair :
            (A, b) = (A, ModuleLWE.sample A s (fun i => b i - innerPoly s (fun j => A i j))) :=
          Prod.ext rfl hsample.symm
        simp only [hpair, ↓reduceIte, PMF.pi_apply]
      · intro e hne
        have hpair_ne : (A, b) ≠ (A, ModuleLWE.sample A s e) := by
          intro heq
          apply hne
          funext i
          have h2 := congrFun (congrArg Prod.snd heq) i
          simp only [ModuleLWE.sample, moduleSISMap, Pi.add_apply] at h2
          change e i = b i - innerPoly s (fun j => A i j)
          have h2' : b i = innerPoly (fun j => A i j) s + e i := h2
          rw [innerPoly_comm (fun j => A i j) s] at h2'
          exact eq_sub_iff_add_eq'.mpr h2'.symm
        simp only [hpair_ne, ↓reduceIte]
    · intro M hM
      refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun e => ?_)
      split_ifs with heq
      · exact absurd (congrArg Prod.fst heq).symm hM
      · rfl
  rw [hlhs, hrhs, Finset.prod_mul_distrib]
  congr 1
  simp only [PMF.uniformOfFintype_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcard :
      Fintype.card (Matrix (Fin m) (Fin k) (Fin n → ZMod q)) =
        (Fintype.card (Fin k → Fin n → ZMod q)) ^ m := by
    change Fintype.card (Fin m → Fin k → Fin n → ZMod q) = _
    rw [Fintype.card_fun, Fintype.card_fin]
  rw [hcard, Nat.cast_pow, ENNReal.inv_pow]

/-- The Search-MLWE experiment (`Search-MLWE_{q,χ,m,k}`, Definition 7, `main.tex:150-152`):
draw a uniform secret `s ∈ R_q^k`, a uniform matrix `A ∈ R_q^{m × k}`, and `m` independent
noise polynomials `e_i ← χ`; the solver wins iff it recovers `s` from `(A, A · s + e)`. -/
noncomputable def searchMLWEExperiment {m k n q : ℕ} [NeZero q]
    (χ : PMF (Fin n → ZMod q))
    (solver : Matrix (Fin m) (Fin k) (Fin n → ZMod q) →
      (Fin m → Fin n → ZMod q) → ProbComp (Fin k → Fin n → ZMod q)) :
    PMF Bool :=
  (PMF.uniformOfFintype (Fin k → Fin n → ZMod q)).bind fun s =>
    (PMF.uniformOfFintype (Matrix (Fin m) (Fin k) (Fin n → ZMod q))).bind fun A =>
      (PMF.pi fun _ : Fin m => χ).bind fun e =>
        (ProbComp.eval (solver A (ModuleLWE.sample A s e))).map fun s' => decide (s' = s)

/-- Success probability of a Search-MLWE solver (Definition 7, `main.tex:150-152`). -/
noncomputable def searchMLWEAdvantage {m k n q : ℕ} [NeZero q]
    (χ : PMF (Fin n → ZMod q))
    (solver : Matrix (Fin m) (Fin k) (Fin n → ZMod q) →
      (Fin m → Fin n → ZMod q) → ProbComp (Fin k → Fin n → ZMod q)) : ℝ≥0 :=
  Game.succProbability (searchMLWEExperiment χ solver)

/-- Information-theoretic baseline for Search-MLWE: when the error distribution `χ` is uniform on
`R_q`, the samples carry zero information about `s`, so every solver succeeds with probability
exactly `1 / q^(k * n)`. -/
theorem searchMLWEAdvantage_uniform_noise {m k n q : ℕ} [NeZero q]
    (solver : Matrix (Fin m) (Fin k) (Fin n → ZMod q) →
      (Fin m → Fin n → ZMod q) → ProbComp (Fin k → Fin n → ZMod q)) :
    searchMLWEAdvantage (m := m) (k := k) (n := n) (q := q)
        (PMF.uniformOfFintype (Fin n → ZMod q)) solver =
      ((q ^ (k * n) : ℕ) : ℝ≥0)⁻¹ := by
  have hunif_e :
      (PMF.pi fun _ : Fin m => PMF.uniformOfFintype (Fin n → ZMod q)) =
        PMF.uniformOfFintype (Fin m → Fin n → ZMod q) := by
    ext e
    simp only [PMF.pi_apply, PMF.uniformOfFintype_apply, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fun, Nat.cast_pow, ENNReal.inv_pow]
  have hexp :
      searchMLWEExperiment (PMF.uniformOfFintype (Fin n → ZMod q)) solver =
        (PMF.uniformOfFintype (Matrix (Fin m) (Fin k) (Fin n → ZMod q))).bind fun A =>
          (PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).bind fun b =>
            (ProbComp.eval (solver A b)).bind fun s' =>
              (PMF.uniformOfFintype (Fin k → Fin n → ZMod q)).map fun s => decide (s' = s) := by
    simp only [searchMLWEExperiment, hunif_e]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun A => ?_)
    have hshift : ∀ s : Fin k → Fin n → ZMod q,
        (PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).bind (fun e =>
          (ProbComp.eval (solver A (ModuleLWE.sample A s e))).map fun s' => decide (s' = s)) =
        (PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).bind fun b =>
          (ProbComp.eval (solver A b)).map fun s' => decide (s' = s) := by
      intro s
      have hmap :
          (PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).map
              (Equiv.addLeft (moduleSISMap A s)) =
            PMF.uniformOfFintype (Fin m → Fin n → ZMod q) :=
        Cslib.Probability.PMF.uniformOfFintype_map_equiv (Equiv.addLeft (moduleSISMap A s))
      conv_rhs => rw [← hmap]
      rw [PMF.bind_map]
      rfl
    simp_rw [hshift]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun b => ?_)
    change (PMF.uniformOfFintype (Fin k → Fin n → ZMod q)).bind
        (fun s => (ProbComp.eval (solver A b)).bind fun s' => PMF.pure (decide (s' = s))) = _
    rw [PMF.bind_comm]
    rfl
  have htrue : (searchMLWEExperiment (PMF.uniformOfFintype (Fin n → ZMod q)) solver) true =
      ((q ^ (k * n) : ℕ) : ENNReal)⁻¹ := by
    rw [hexp]
    have hinner : ∀ s' : Fin k → Fin n → ZMod q,
        ((PMF.uniformOfFintype (Fin k → Fin n → ZMod q)).map fun s => decide (s' = s)) true =
          ((q ^ (k * n) : ℕ) : ENNReal)⁻¹ := by
      intro s'
      rw [PMF.map_apply, tsum_eq_single s']
      · simp only [decide_true, ↓reduceIte, PMF.uniformOfFintype_apply, Fintype.card_fun,
          Fintype.card_fin, ZMod.card, ← pow_mul, mul_comm]
      · intro s hs
        have hne : decide (s' = s) ≠ true := by
          simp [Ne.symm hs]
        simp [hne.symm]
    simp only [PMF.bind_apply, hinner, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [searchMLWEAdvantage, Game.succProbability, htrue]
  rw [ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]

/-- The Decision-MLWE hardness assumption (`Decision-MLWE_{q,χ,m,k}`, Definition 8,
`main.tex:155-157`), directly recalling `Cslib.Crypto.DecisionModuleLWE`. -/
abbrev DecisionMLWE (m k n q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (χ : (κ : ℕ) → PMF (Fin (n κ) → ZMod (q κ))) : Prop :=
  DecisionModuleLWE m k n q χ

/-- Decision-MLWE advantage of a fixed-instance distinguisher (Definition 8, `main.tex:155-157`),
directly recalling `Cslib.Crypto.ModuleLWE.advantage`. -/
noncomputable abbrev decisionMLWEAdvantage {m k n q : ℕ} [NeZero q]
    (χ : PMF (Fin n → ZMod q))
    (D : Matrix (Fin m) (Fin k) (Fin n → ZMod q) →
      (Fin m → Fin n → ZMod q) → ProbComp Bool) : ℝ≥0 :=
  ModuleLWE.advantage (PMF.uniformOfFintype (Fin k → Fin n → ZMod q))
    (PMF.pi fun _ : Fin m => χ) D

end Papers.arxiv_2504_06744
