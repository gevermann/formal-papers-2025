module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrés Rubiano, "Smooth geometry of graded
   skew Clifford algebras", arXiv:2511.15113 (v1), https://arxiv.org/abs/2511.15113. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.QuantumGroup.QuantumAffineSpace.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
# Twisted Exterior Algebra over Multi-Parameter Quantum Affine Space

This module formalizes under standard Lean axioms the graded `k`-algebra `TwistedExteriorAlgebra q`
of twisted differential forms over `QuantumAffineSpace q`, including diagonal generator-scaling
automorphisms `scaleAut`, the multiplicative 2-cocycle `wedgeSign` and its associativity identity,
the ring and `k`-algebra structures on `TwistedExteriorAlgebra q`, the degree-zero inclusion
`ιForm`, and the internal `ℕ`-grading `exteriorGrade q`.

## Main declarations

- `Papers.arxiv_2511_15113.TwistedExteriorAlgebra`: right-module Grassmann coordinate carrier
  `Finset (Fin n) → QuantumAffineSpace q`.
- `Papers.arxiv_2511_15113.scaleHom`, `Papers.arxiv_2511_15113.scaleAut`: diagonal
  generator-scaling algebra endomorphisms and automorphisms of `QuantumAffineSpace q`.
- `Papers.arxiv_2511_15113.wedgeSign`, `Papers.arxiv_2511_15113.wedgeSign_assoc`,
  `Papers.arxiv_2511_15113.wedgeSign_isUnit`: multiplicative 2-cocycle governing twisted wedge
  products of basis differentials.
- `Papers.arxiv_2511_15113.TwistedExteriorAlgebra.mkForm`,
  `Papers.arxiv_2511_15113.TwistedExteriorAlgebra.basisForm`,
  `Papers.arxiv_2511_15113.TwistedExteriorAlgebra.ιForm`: Grassmann component embeddings, basis
  differentials `dx_I`, ring/algebra structures, and degree-zero inclusion.
- `Papers.arxiv_2511_15113.exteriorGrade`,
  `Papers.arxiv_2511_15113.instGradedAlgebraExteriorGrade`: internal `ℕ`-grading by Grassmann
  cardinality.

## Source correspondence

- `main.tex` (`arXiv:2511.15113v1`), Section 3
  (`\label{Auto1}`, lines 551–676).

## Formalization Notes

None in this module.
-/

public section

open scoped DirectSum Matrix

namespace Papers.arxiv_2511_15113

section TwistedExterior

/-- Carrier of the twisted exterior algebra $\Omega(\mathcal{O}_{\mathbf{q}}(k^n))$ over
`QuantumAffineSpace q`, represented as right-module coordinate functions
`Finset (Fin n) → QuantumAffineSpace q` in the basis `dx_I`. -/
@[ext]
structure TwistedExteriorAlgebra {k : Type*} [CommRing k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) k) where
  /-- Right `QuantumAffineSpace q`-coefficient attached to each Grassmann index set `I`. -/
  coeffForm : Finset (Fin n) → QuantumAffineSpace q

section ScalingAndCocycle
variable {k : Type*} [CommRing k] {n : ℕ}

private lemma isUnit_finset_prod {R ι : Type*} [CommMonoid R] (s : Finset ι) (f : ι → R)
    (hf : ∀ i ∈ s, IsUnit (f i)) : IsUnit (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Diagonal generator-scaling `k`-algebra endomorphism of `QuantumAffineSpace q` attached to
`J : Finset (Fin n)`, sending `gen r ↦ (∏ j ∈ J, q j r) • gen r`. -/
noncomputable def scaleHom (q : Matrix (Fin n) (Fin n) k) (J : Finset (Fin n)) :
    QuantumAffineSpace q →ₐ[k] QuantumAffineSpace q :=
  QuantumAffineSpace.lift (fun r ↦ (∏ j ∈ J, q j r) • QuantumAffineSpace.gen r) fun r s hrs ↦ by
    rw [smul_mul_smul_comm, QuantumAffineSpace.gen_mul_gen_of_lt hrs,
      smul_mul_smul_comm, mul_comm (∏ j ∈ J, q j s), smul_comm]

@[simp, grind =] theorem scaleHom_gen (q : Matrix (Fin n) (Fin n) k) (J : Finset (Fin n))
    (r : Fin n) :
    scaleHom q J (QuantumAffineSpace.gen r) = (∏ j ∈ J, q j r) • QuantumAffineSpace.gen r :=
  QuantumAffineSpace.lift_gen _ _ r

private noncomputable def scaleHomInv (q : Matrix (Fin n) (Fin n) k) (J : Finset (Fin n)) :
    QuantumAffineSpace q →ₐ[k] QuantumAffineSpace q :=
  QuantumAffineSpace.lift (fun r ↦ (∏ j ∈ J, q r j) • QuantumAffineSpace.gen r) fun r s hrs ↦ by
    rw [smul_mul_smul_comm, QuantumAffineSpace.gen_mul_gen_of_lt hrs,
      smul_mul_smul_comm, mul_comm (∏ j ∈ J, q s j), smul_comm]

private lemma list_prod_smul_pow {A : Type*} [Semiring A] [Algebra k A]
    (c : Fin n → k) (x : Fin n → A) (α : Fin n → ℕ) :
    ∀ l : List (Fin n),
      (l.map fun r ↦ (c r • x r) ^ α r).prod =
        (l.map fun r ↦ c r ^ α r).prod • (l.map fun r ↦ x r ^ α r).prod
  | [] => by simp
  | a :: t => by
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
      smul_pow, list_prod_smul_pow c x α t, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      smul_smul]

/-- Action of `scaleHom q J` on a PBW basis monomial `QuantumAffineSpace.basis α`. -/
theorem scaleHom_basis (q : Matrix (Fin n) (Fin n) k) (J : Finset (Fin n)) (α : Fin n → ℕ) :
    scaleHom q J (QuantumAffineSpace.basis α) =
      (∏ r : Fin n, (∏ j ∈ J, q j r) ^ α r) • QuantumAffineSpace.basis α := by
  rw [scaleHom, QuantumAffineSpace.lift_basis,
    list_prod_smul_pow (fun r ↦ ∏ j ∈ J, q j r) QuantumAffineSpace.gen α (List.finRange n),
    ← Fin.prod_univ_def, ← QuantumAffineSpace.basis_eq_list_prod]

@[simp] theorem scaleHom_empty (q : Matrix (Fin n) (Fin n) k) :
    scaleHom q ∅ = AlgHom.id k (QuantumAffineSpace q) :=
  QuantumAffineSpace.algHom_ext fun r ↦ by simp

/-- Composition of `scaleHom` over disjoint index sets equals `scaleHom` on their union. -/
theorem scaleHom_union {q : Matrix (Fin n) (Fin n) k} {J K : Finset (Fin n)} (hJK : Disjoint J K)
    (f : QuantumAffineSpace q) : scaleHom q K (scaleHom q J f) = scaleHom q (J ∪ K) f := by
  have heq : (scaleHom q K).comp (scaleHom q J) = scaleHom q (J ∪ K) :=
    QuantumAffineSpace.algHom_ext fun r ↦ by
      simp only [AlgHom.comp_apply, scaleHom_gen, map_smul, smul_smul, Finset.prod_union hJK]
  exact AlgHom.congr_fun heq f

/-- Diagonal generator-scaling `k`-algebra automorphism of `QuantumAffineSpace q` attached to
`J : Finset (Fin n)` for multiplicatively antisymmetric `q`. -/
noncomputable def scaleAut (q : Matrix (Fin n) (Fin n) k) (hq : q.IsMultAntisymmetric)
    (J : Finset (Fin n)) : QuantumAffineSpace q ≃ₐ[k] QuantumAffineSpace q := by
  refine AlgEquiv.ofAlgHom (scaleHom q J) (scaleHomInv q J)
    (QuantumAffineSpace.algHom_ext fun r ↦ ?_) (QuantumAffineSpace.algHom_ext fun r ↦ ?_)
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, scaleHomInv, QuantumAffineSpace.lift_gen,
      map_smul, scaleHom_gen, smul_smul, ← Finset.prod_mul_distrib]
    rw [Finset.prod_eq_one fun j _ ↦ hq.mul_swap r j, one_smul]
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, scaleHom_gen, map_smul, scaleHomInv,
      QuantumAffineSpace.lift_gen, smul_smul, ← Finset.prod_mul_distrib]
    rw [Finset.prod_eq_one fun j _ ↦ hq.mul_swap j r, one_smul]

@[simp] theorem scaleAut_apply (q : Matrix (Fin n) (Fin n) k) (hq : q.IsMultAntisymmetric)
    (J : Finset (Fin n)) (f : QuantumAffineSpace q) :
    scaleAut q hq J f = scaleHom q J f := by rfl
@[simp] theorem scaleAut_empty (q : Matrix (Fin n) (Fin n) k) (hq : q.IsMultAntisymmetric) :
    scaleAut q hq ∅ = AlgEquiv.refl := AlgEquiv.ext fun f ↦ by simp [scaleAut_apply]

/-- Composition of `scaleAut` over disjoint index sets equals `scaleAut` on their union. -/
theorem scaleAut_union (q : Matrix (Fin n) (Fin n) k) (hq : q.IsMultAntisymmetric)
    {J K : Finset (Fin n)} (hJK : Disjoint J K) (f : QuantumAffineSpace q) :
    scaleAut q hq K (scaleAut q hq J f) = scaleAut q hq (J ∪ K) f := scaleHom_union hJK f

/-- Action of `scaleAut q hq J` on a PBW basis monomial. -/
theorem scaleAut_basis (q : Matrix (Fin n) (Fin n) k) (hq : q.IsMultAntisymmetric)
    (J : Finset (Fin n)) (α : Fin n → ℕ) :
    scaleAut q hq J (QuantumAffineSpace.basis α) =
      (∏ r : Fin n, (∏ j ∈ J, q j r) ^ α r) • QuantumAffineSpace.basis α := scaleHom_basis q J α

/-- Multiplicative 2-cocycle `∏ i ∈ I, ∏ j ∈ J.filter (· < i), (-q j i)` governing the twisted
wedge product of basis differentials `dx_I` and `dx_J`. -/
def wedgeSign (q : Matrix (Fin n) (Fin n) k) (I J : Finset (Fin n)) : k :=
  ∏ i ∈ I, ∏ j ∈ J.filter (· < i), (-q j i)

theorem wedgeSign_def (q : Matrix (Fin n) (Fin n) k) (I J : Finset (Fin n)) :
    wedgeSign q I J = ∏ i ∈ I, ∏ j ∈ J.filter (· < i), (-q j i) := by rfl
@[simp, grind =] theorem wedgeSign_empty_left (q : Matrix (Fin n) (Fin n) k) (J : Finset (Fin n)) :
    wedgeSign q ∅ J = 1 := by simp [wedgeSign]
@[simp, grind =] theorem wedgeSign_empty_right (q : Matrix (Fin n) (Fin n) k) (I : Finset (Fin n)) :
    wedgeSign q I ∅ = 1 := by simp [wedgeSign]

/-- Associativity 2-cocycle identity for `wedgeSign` on pairwise disjoint index sets under
standard Lean axioms. -/
theorem wedgeSign_assoc (q : Matrix (Fin n) (Fin n) k) {I J K : Finset (Fin n)}
    (hIJ : Disjoint I J) (hJK : Disjoint J K) :
    wedgeSign q I J * wedgeSign q (I ∪ J) K = wedgeSign q J K * wedgeSign q I (J ∪ K) := by
  have hL : wedgeSign q (I ∪ J) K = wedgeSign q I K * wedgeSign q J K := by
    simp only [wedgeSign, Finset.prod_union hIJ]
  have hR : wedgeSign q I (J ∪ K) = wedgeSign q I J * wedgeSign q I K := by
    simp only [wedgeSign, Finset.filter_union]; rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦
      Finset.prod_union (hJK.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  rw [hL, hR]; ring

/-- Every value of `wedgeSign q I J` is a unit when `q` is multiplicatively antisymmetric. -/
theorem wedgeSign_isUnit {q : Matrix (Fin n) (Fin n) k} (hq : q.IsMultAntisymmetric)
    (I J : Finset (Fin n)) : IsUnit (wedgeSign q I J) :=
  isUnit_finset_prod _ _ fun _ _ ↦ isUnit_finset_prod _ _ fun j _ ↦ (hq.isUnit j _).neg

end ScalingAndCocycle

section ExteriorAlgebraStructure
variable {k : Type*} [CommRing k] {n : ℕ} {q : Matrix (Fin n) (Fin n) k}

namespace TwistedExteriorAlgebra

/-- Zero element of `TwistedExteriorAlgebra q`. -/
instance instZero : Zero (TwistedExteriorAlgebra q) := ⟨⟨0⟩⟩
/-- Addition on `TwistedExteriorAlgebra q`. -/
noncomputable instance instAdd : Add (TwistedExteriorAlgebra q) :=
  ⟨fun ω η ↦ ⟨ω.coeffForm + η.coeffForm⟩⟩
/-- Negation on `TwistedExteriorAlgebra q`. -/
noncomputable instance instNeg : Neg (TwistedExteriorAlgebra q) := ⟨fun ω ↦ ⟨-ω.coeffForm⟩⟩
/-- Subtraction on `TwistedExteriorAlgebra q`. -/
noncomputable instance instSub : Sub (TwistedExteriorAlgebra q) :=
  ⟨fun ω η ↦ ⟨ω.coeffForm - η.coeffForm⟩⟩
/-- Natural-number scalar action on `TwistedExteriorAlgebra q`. -/
noncomputable instance instSMulNat : SMul ℕ (TwistedExteriorAlgebra q) :=
  ⟨fun m ω ↦ ⟨m • ω.coeffForm⟩⟩
/-- Integer scalar action on `TwistedExteriorAlgebra q`. -/
noncomputable instance instSMulInt : SMul ℤ (TwistedExteriorAlgebra q) :=
  ⟨fun m ω ↦ ⟨m • ω.coeffForm⟩⟩
/-- Base-ring scalar action on `TwistedExteriorAlgebra q`. -/
noncomputable instance instSMul : SMul k (TwistedExteriorAlgebra q) :=
  ⟨fun c ω ↦ ⟨c • ω.coeffForm⟩⟩

@[simp] theorem coeffForm_zero (I : Finset (Fin n)) :
    (0 : TwistedExteriorAlgebra q).coeffForm I = 0 := by rfl
@[simp] theorem coeffForm_add (ω η : TwistedExteriorAlgebra q) (I : Finset (Fin n)) :
    (ω + η).coeffForm I = ω.coeffForm I + η.coeffForm I := by rfl
@[simp] theorem coeffForm_neg (ω : TwistedExteriorAlgebra q) (I : Finset (Fin n)) :
    (-ω).coeffForm I = -ω.coeffForm I := by rfl
@[simp] theorem coeffForm_sub (ω η : TwistedExteriorAlgebra q) (I : Finset (Fin n)) :
    (ω - η).coeffForm I = ω.coeffForm I - η.coeffForm I := by rfl
@[simp] theorem coeffForm_smul (c : k) (ω : TwistedExteriorAlgebra q) (I : Finset (Fin n)) :
    (c • ω).coeffForm I = c • ω.coeffForm I := by rfl

/-- Additive commutative group structure on `TwistedExteriorAlgebra q`. -/
noncomputable instance instAddCommGroup : AddCommGroup (TwistedExteriorAlgebra q) :=
  Function.Injective.addCommGroup coeffForm (fun _ _ ↦ TwistedExteriorAlgebra.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- `k`-module structure on `TwistedExteriorAlgebra q`. -/
noncomputable instance instModule : Module k (TwistedExteriorAlgebra q) :=
  Function.Injective.module k ⟨⟨coeffForm, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ TwistedExteriorAlgebra.ext) (fun _ _ ↦ rfl)

@[simp] theorem coeffForm_sum {ι : Type*} (s : Finset ι) (g : ι → TwistedExteriorAlgebra q)
    (I : Finset (Fin n)) : (∑ x ∈ s, g x).coeffForm I = ∑ x ∈ s, (g x).coeffForm I := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, coeffForm_add, ih, Finset.sum_insert ha]

/-- `k`-linear embedding placing a `QuantumAffineSpace q` coefficient on Grassmann set `I`. -/
noncomputable def mkForm (q : Matrix (Fin n) (Fin n) k) (I : Finset (Fin n)) :
    QuantumAffineSpace q →ₗ[k] TwistedExteriorAlgebra q where
  toFun f := ⟨fun L ↦ if L = I then f else 0⟩
  map_add' f g := TwistedExteriorAlgebra.ext <| funext fun L ↦ by
    change (if L = I then f + g else 0) = (if L = I then f else 0) + (if L = I then g else 0)
    split_ifs <;> simp
  map_smul' c f := TwistedExteriorAlgebra.ext <| funext fun L ↦ by
    change (if L = I then c • f else 0) = c • (if L = I then f else 0)
    split_ifs <;> simp

@[simp] theorem coeffForm_mkForm (I L : Finset (Fin n)) (f : QuantumAffineSpace q) :
    (mkForm q I f).coeffForm L = if L = I then f else 0 := by rfl

/-- Basis differential `dx_I = mkForm q I 1` in `TwistedExteriorAlgebra q`. -/
noncomputable def basisForm (q : Matrix (Fin n) (Fin n) k) (I : Finset (Fin n)) :
    TwistedExteriorAlgebra q := mkForm q I 1

@[simp] theorem coeffForm_basisForm (I L : Finset (Fin n)) :
    (basisForm q I).coeffForm L = if L = I then 1 else 0 := by rfl

/-- Coordinate expansion of any element of `TwistedExteriorAlgebra q` over Grassmann subsets. -/
theorem eq_sum_mkForm (ω : TwistedExteriorAlgebra q) :
    ω = ∑ I : Finset (Fin n), mkForm q I (ω.coeffForm I) :=
  TwistedExteriorAlgebra.ext <| funext fun _ ↦ by simp [coeffForm_sum]

/-- Multiplicative identity `1 = mkForm q ∅ 1` in `TwistedExteriorAlgebra q`. -/
noncomputable instance instOne : One (TwistedExteriorAlgebra q) := ⟨mkForm q ∅ 1⟩
theorem one_def : (1 : TwistedExteriorAlgebra q) = mkForm q ∅ 1 := by rfl

/-- Twisted exterior multiplication on `TwistedExteriorAlgebra q`. -/
noncomputable instance instMul : Mul (TwistedExteriorAlgebra q) where
  mul ω η := ⟨fun L ↦
    ∑ p ∈ (Finset.univ : Finset (Finset (Fin n) × Finset (Fin n))).filter
        (fun p ↦ Disjoint p.1 p.2 ∧ p.1 ∪ p.2 = L),
      wedgeSign q p.1 p.2 • (scaleHom q p.2 (ω.coeffForm p.1) * η.coeffForm p.2)⟩

theorem coeffForm_mul (ω η : TwistedExteriorAlgebra q) (L : Finset (Fin n)) :
    (ω * η).coeffForm L =
      ∑ p ∈ (Finset.univ : Finset (Finset (Fin n) × Finset (Fin n))).filter
          (fun p ↦ Disjoint p.1 p.2 ∧ p.1 ∪ p.2 = L),
        wedgeSign q p.1 p.2 • (scaleHom q p.2 (ω.coeffForm p.1) * η.coeffForm p.2) := by rfl

@[simp] theorem mkForm_mul_mkForm (I J : Finset (Fin n)) (f g : QuantumAffineSpace q) :
    mkForm q I f * mkForm q J g =
      if Disjoint I J then wedgeSign q I J • mkForm q (I ∪ J) (scaleHom q J f * g) else 0 := by
  refine TwistedExteriorAlgebra.ext (funext fun L ↦ ?_)
  rw [coeffForm_mul]
  by_cases hIJ : Disjoint I J
  · simp only [hIJ, ↓reduceIte, coeffForm_smul, coeffForm_mkForm]
    by_cases hL : L = I ∪ J
    · subst hL; rw [Finset.sum_eq_single (I, J)]
      · simp
      · rintro ⟨A, B⟩ _ hne
        by_cases hA : A = I
        · subst hA; simp [show B ≠ J from fun h ↦ hne (Prod.ext rfl h)]
        · simp [hA]
      · intro hn; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIJ, rfl⟩) hn
    · simp only [hL, ↓reduceIte, smul_zero]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rcases Finset.mem_filter.mp hp with ⟨_, _, hun⟩
      by_cases h1 : p.1 = I
      · simp [show p.2 ≠ J from fun h2 ↦ hL (hun ▸ h1 ▸ h2 ▸ rfl)]
      · simp [h1]
  · simp only [hIJ, ↓reduceIte, coeffForm_zero]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rcases Finset.mem_filter.mp hp with ⟨_, hdisj, _⟩
    by_cases h1 : p.1 = I
    · simp [show p.2 ≠ J from fun h2 ↦ hIJ (h1 ▸ h2 ▸ hdisj)]
    · simp [h1]

/-- Right action of `mkForm q ∅ f` on `basisForm q I`. -/
theorem basisForm_mul_mkForm_empty (I : Finset (Fin n)) (f : QuantumAffineSpace q) :
    basisForm q I * mkForm q ∅ f = mkForm q I f := by simp [basisForm]
/-- Twisted left action of `mkForm q ∅ f` on `basisForm q I` via `scaleHom q I`. -/
theorem mkForm_empty_mul_basisForm (I : Finset (Fin n)) (f : QuantumAffineSpace q) :
    mkForm q ∅ f * basisForm q I = mkForm q I (scaleHom q I f) := by simp [basisForm]
/-- Product of basis differentials `dx_I * dx_J`. -/
theorem basisForm_mul_basisForm (I J : Finset (Fin n)) :
    basisForm q I * basisForm q J =
      if Disjoint I J then wedgeSign q I J • basisForm q (I ∪ J) else 0 := by simp [basisForm]

private theorem left_distrib_aux (ω η ζ : TwistedExteriorAlgebra q) :
    ω * (η + ζ) = ω * η + ω * ζ := TwistedExteriorAlgebra.ext <| funext fun _ ↦ by
  simp only [coeffForm_mul, coeffForm_add, mul_add, smul_add, Finset.sum_add_distrib]
private theorem right_distrib_aux (ω η ζ : TwistedExteriorAlgebra q) :
    (ω + η) * ζ = ω * ζ + η * ζ := TwistedExteriorAlgebra.ext <| funext fun _ ↦ by
  simp only [coeffForm_mul, coeffForm_add, map_add, add_mul, smul_add, Finset.sum_add_distrib]
private theorem zero_mul_aux (ω : TwistedExteriorAlgebra q) : 0 * ω = 0 :=
  TwistedExteriorAlgebra.ext <| funext fun _ ↦ by simp [coeffForm_mul]
private theorem mul_zero_aux (ω : TwistedExteriorAlgebra q) : ω * 0 = 0 :=
  TwistedExteriorAlgebra.ext <| funext fun _ ↦ by simp [coeffForm_mul]
private theorem smul_mul_aux (c : k) (ω η : TwistedExteriorAlgebra q) :
    (c • ω) * η = c • (ω * η) := TwistedExteriorAlgebra.ext <| funext fun _ ↦ by
  simp only [coeffForm_mul, coeffForm_smul, map_smul, smul_mul_assoc, Finset.smul_sum, smul_comm c]
private theorem mul_smul_aux (c : k) (ω η : TwistedExteriorAlgebra q) :
    ω * (c • η) = c • (ω * η) := TwistedExteriorAlgebra.ext <| funext fun _ ↦ by
  simp only [coeffForm_mul, coeffForm_smul, mul_smul_comm, Finset.smul_sum, smul_comm c]

private theorem mkForm_mul_assoc (I J K : Finset (Fin n)) (f g h : QuantumAffineSpace q) :
    mkForm q I f * mkForm q J g * mkForm q K h = mkForm q I f * (mkForm q J g * mkForm q K h) := by
  have hiff : (Disjoint I J ∧ Disjoint (I ∪ J) K) ↔ (Disjoint J K ∧ Disjoint I (J ∪ K)) := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right]; tauto
  by_cases h1 : Disjoint I J ∧ Disjoint (I ∪ J) K
  · have h2 : Disjoint J K ∧ Disjoint I (J ∪ K) := hiff.mp h1
    rw [mkForm_mul_mkForm, ite_eq_left_iff.mpr (fun hc ↦ absurd h1.1 hc), smul_mul_aux,
      mkForm_mul_mkForm, ite_eq_left_iff.mpr (fun hc ↦ absurd h1.2 hc),
      mkForm_mul_mkForm J K, ite_eq_left_iff.mpr (fun hc ↦ absurd h2.1 hc), mul_smul_aux,
      mkForm_mul_mkForm, ite_eq_left_iff.mpr (fun hc ↦ absurd h2.2 hc)]
    simp only [smul_smul, Finset.union_assoc, map_mul, scaleHom_union h2.1, mul_assoc]
    rw [wedgeSign_assoc q h1.1 h2.1]
  · have h2 : ¬(Disjoint J K ∧ Disjoint I (J ∪ K)) := fun hc ↦ h1 (hiff.mpr hc)
    have hrhs : mkForm q I f * (mkForm q J g * mkForm q K h) = 0 := by
      by_cases hJK : Disjoint J K
      · simp [mkForm_mul_mkForm, hJK, show ¬Disjoint I (J ∪ K) from fun hc ↦ h2 ⟨hJK, hc⟩,
          mul_smul_aux]
      · simp [mkForm_mul_mkForm, hJK, mul_zero_aux]
    rw [hrhs]
    by_cases hIJ : Disjoint I J
    · simp [mkForm_mul_mkForm, hIJ, show ¬Disjoint (I ∪ J) K from fun hc ↦ h1 ⟨hIJ, hc⟩,
        smul_mul_aux]
    · simp [mkForm_mul_mkForm, hIJ, zero_mul_aux]

/-- Associative unital ring structure on `TwistedExteriorAlgebra q`. -/
noncomputable instance instRing : Ring (TwistedExteriorAlgebra q) where
  left_distrib := by exact left_distrib_aux
  right_distrib := by exact right_distrib_aux
  zero_mul := by exact zero_mul_aux
  mul_zero := by exact mul_zero_aux
  mul_assoc ω η ζ := by
    have hL : ∀ (u : TwistedExteriorAlgebra q) (s : Finset (Finset (Fin n)))
        (F : Finset (Fin n) → TwistedExteriorAlgebra q),
        (∑ x ∈ s, F x) * u = ∑ x ∈ s, F x * u := by
      intro u s F; induction s using Finset.induction_on with
      | empty => simp [zero_mul_aux]
      | insert a s ha ih => rw [Finset.sum_insert ha, right_distrib_aux, ih, Finset.sum_insert ha]
    have hR : ∀ (u : TwistedExteriorAlgebra q) (s : Finset (Finset (Fin n)))
        (F : Finset (Fin n) → TwistedExteriorAlgebra q),
        u * (∑ x ∈ s, F x) = ∑ x ∈ s, u * F x := by
      intro u s F; induction s using Finset.induction_on with
      | empty => simp [mul_zero_aux]
      | insert a s ha ih => rw [Finset.sum_insert ha, left_distrib_aux, ih, Finset.sum_insert ha]
    conv_lhs => rw [eq_sum_mkForm ω, eq_sum_mkForm η, eq_sum_mkForm ζ]
    conv_rhs => rw [eq_sum_mkForm ω, eq_sum_mkForm η, eq_sum_mkForm ζ]
    simp_rw [hL, hR, hL, mkForm_mul_assoc]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  one_mul ω := by
    rw [eq_sum_mkForm ω, one_def]
    induction (Finset.univ : Finset (Finset (Fin n))) using Finset.induction_on with
    | empty => exact mul_zero_aux _
    | insert I s hI ih => rw [Finset.sum_insert hI, left_distrib_aux, ih, mkForm_mul_mkForm]; simp
  mul_one ω := by
    rw [eq_sum_mkForm ω, one_def]
    induction (Finset.univ : Finset (Finset (Fin n))) using Finset.induction_on with
    | empty => exact zero_mul_aux _
    | insert I s hI ih => rw [Finset.sum_insert hI, right_distrib_aux, ih, mkForm_mul_mkForm]; simp

/-- `k`-algebra structure on `TwistedExteriorAlgebra q`. -/
noncomputable instance instAlgebra : Algebra k (TwistedExteriorAlgebra q) where
  algebraMap :=
    { toFun := fun c ↦ c • (1 : TwistedExteriorAlgebra q), map_one' := one_smul k 1,
      map_mul' := fun _ _ ↦ by
        rw [mul_smul_aux, smul_mul_aux, mul_one, ← mul_smul, mul_comm, mul_smul],
      map_zero' := zero_smul k 1, map_add' := fun c d ↦ add_smul c d 1 }
  commutes' c ω := by
    change (c • (1 : TwistedExteriorAlgebra q)) * ω = ω * (c • (1 : TwistedExteriorAlgebra q))
    rw [smul_mul_aux, mul_smul_aux, one_mul, mul_one]
  smul_def' c ω := by
    change c • ω = (c • (1 : TwistedExteriorAlgebra q)) * ω; rw [smul_mul_aux, one_mul]

/-- Canonical degree-zero `k`-algebra inclusion of `QuantumAffineSpace q` into
`TwistedExteriorAlgebra q`. -/
noncomputable def ιForm (q : Matrix (Fin n) (Fin n) k) :
    QuantumAffineSpace q →ₐ[k] TwistedExteriorAlgebra q :=
  AlgHom.ofLinearMap (mkForm q ∅) rfl fun _ _ ↦ by simp

@[simp] theorem ιForm_apply (f : QuantumAffineSpace q) : ιForm q f = mkForm q ∅ f := by rfl

/-- Injectivity of `TwistedExteriorAlgebra.ιForm q`. -/
theorem ιForm_injective : Function.Injective (ιForm q) := fun _ _ h ↦ by
  simpa using congrArg (fun ω : TwistedExteriorAlgebra q ↦ ω.coeffForm ∅) h

end TwistedExteriorAlgebra

/-- Homogeneous `k`-submodule of `m`-forms in `TwistedExteriorAlgebra q`. -/
def exteriorGrade (q : Matrix (Fin n) (Fin n) k) (m : ℕ) :
    Submodule k (TwistedExteriorAlgebra q) where
  carrier := {ω | ∀ I : Finset (Fin n), I.card ≠ m → ω.coeffForm I = 0}
  zero_mem' _ _ := rfl
  add_mem' hω hη I hI := by rw [TwistedExteriorAlgebra.coeffForm_add, hω I hI, hη I hI, add_zero]
  smul_mem' _ _ hω I hI := by rw [TwistedExteriorAlgebra.coeffForm_smul, hω I hI, smul_zero]

@[simp, grind =] theorem mem_exteriorGrade_iff (m : ℕ) (ω : TwistedExteriorAlgebra q) :
    ω ∈ exteriorGrade q m ↔ ∀ I : Finset (Fin n), I.card ≠ m → ω.coeffForm I = 0 := by rfl

/-- `mkForm q I f` is homogeneous of degree `I.card`. -/
theorem mkForm_mem_exteriorGrade (I : Finset (Fin n)) (f : QuantumAffineSpace q) :
    TwistedExteriorAlgebra.mkForm q I f ∈ exteriorGrade q I.card := fun _ hL ↦ by
  rw [TwistedExteriorAlgebra.coeffForm_mkForm]
  exact ite_eq_right_iff.mpr fun hEq ↦ absurd (hEq ▸ rfl) hL

/-- `basisForm q I` is homogeneous of degree `I.card`. -/
theorem basisForm_mem_exteriorGrade (I : Finset (Fin n)) :
    TwistedExteriorAlgebra.basisForm q I ∈ exteriorGrade q I.card := mkForm_mem_exteriorGrade I 1

/-- Multiplicative `ℕ`-grading on `TwistedExteriorAlgebra q`. -/
instance instGradedMonoidExteriorGrade (q : Matrix (Fin n) (Fin n) k) :
    SetLike.GradedMonoid (exteriorGrade q) where
  one_mem I hI := by
    simp [TwistedExteriorAlgebra.one_def, show I ≠ ∅ from fun h ↦ hI (h ▸ Finset.card_empty)]
  mul_mem m₁ m₂ _ _ hω hη L hL := by
    rw [TwistedExteriorAlgebra.coeffForm_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rcases Finset.mem_filter.mp hp with ⟨_, hdisj, hun⟩
    have hcard : p.1.card + p.2.card ≠ m₁ + m₂ := by
      rwa [← Finset.card_union_of_disjoint hdisj, hun]
    by_cases h1 : p.1.card = m₁
    · rw [hη p.2 (fun h2 ↦ hcard (h1 ▸ h2 ▸ rfl)), mul_zero, smul_zero]
    · rw [hω p.1 h1, map_zero, zero_mul, smul_zero]

/-- Internal `ℕ`-graded `k`-algebra structure on `TwistedExteriorAlgebra q`. -/
noncomputable instance instGradedAlgebraExteriorGrade (q : Matrix (Fin n) (Fin n) k) :
    GradedAlgebra (exteriorGrade q) :=
  let projSub (m : ℕ) : TwistedExteriorAlgebra q →ₗ[k] ↥(exteriorGrade q m) :=
    { toFun := fun ω ↦
        ⟨⟨fun I ↦ if I.card = m then ω.coeffForm I else 0⟩,
          (mem_exteriorGrade_iff m _).mpr fun _ hI ↦
            ite_eq_right_iff.mpr fun hEq ↦ absurd hEq hI⟩
      map_add' := fun ω η ↦ Subtype.ext <| TwistedExteriorAlgebra.ext <| funext fun I ↦ by
        change (if I.card = m then ω.coeffForm I + η.coeffForm I else 0) =
          (if I.card = m then ω.coeffForm I else 0) + (if I.card = m then η.coeffForm I else 0)
        split_ifs <;> simp
      map_smul' := fun c ω ↦ Subtype.ext <| TwistedExteriorAlgebra.ext <| funext fun I ↦ by
        change (if I.card = m then c • ω.coeffForm I else 0) =
          c • (if I.card = m then ω.coeffForm I else 0)
        split_ifs <;> simp }
  let dec : TwistedExteriorAlgebra q →ₗ[k] ⨁ i : ℕ, ↥(exteriorGrade q i) :=
    ∑ m ∈ Finset.range (n + 1),
      (DirectSum.lof k ℕ (fun d ↦ ↥(exteriorGrade q d)) m).comp (projSub m)
  have hDec : DirectSum.Decomposition (exteriorGrade q) :=
    DirectSum.Decomposition.ofLinearMap (exteriorGrade q) dec
      (LinearMap.ext fun ω ↦ by
        simp only [LinearMap.comp_apply, LinearMap.id_apply, dec, LinearMap.sum_apply, map_sum,
          DirectSum.coeLinearMap_lof]
        refine TwistedExteriorAlgebra.ext (funext fun I ↦ ?_)
        rw [TwistedExteriorAlgebra.coeffForm_sum]
        have hI : I.card ∈ Finset.range (n + 1) :=
          Finset.mem_range.mpr (Nat.lt_succ_of_le (I.card_le_univ.trans_eq (Fintype.card_fin n)))
        rw [Finset.sum_eq_single I.card]
        · simp [projSub]
        · intro m _ hm
          simp [projSub, Ne.symm hm]
        · exact absurd hI)
      (DirectSum.linearMap_ext k fun d ↦ LinearMap.ext fun y ↦ by
        simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply, dec,
          LinearMap.sum_apply]
        by_cases hd : d ≤ n
        · rw [Finset.sum_eq_single d]
          · refine congrArg (DirectSum.lof k ℕ (fun i ↦ ↥(exteriorGrade q i)) d)
              (Subtype.ext <| TwistedExteriorAlgebra.ext <| funext fun I ↦ ?_)
            dsimp only [projSub, LinearMap.coe_mk, AddHom.coe_mk]
            split_ifs with hI
            · rfl
            · exact ((mem_exteriorGrade_iff d y.1).mp y.2 I hI).symm
          · intro m _ hmd
            have h0 : projSub m y.1 = 0 := Subtype.ext <|
              TwistedExteriorAlgebra.ext <| funext fun I ↦ by
                dsimp only [projSub, LinearMap.coe_mk, AddHom.coe_mk]
                split_ifs with hI
                · exact (mem_exteriorGrade_iff d y.1).mp y.2 I (hI ▸ hmd)
                · rfl
            rw [h0, map_zero]
          · exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hd))
        · have hy0 : y = 0 := Subtype.ext <| TwistedExteriorAlgebra.ext <| funext fun I ↦
            (mem_exteriorGrade_iff d y.1).mp y.2 I
              (by have := I.card_le_univ.trans_eq (Fintype.card_fin n); omega)
          subst hy0
          simp)
  { instGradedMonoidExteriorGrade q, hDec with }

end ExteriorAlgebraStructure
end TwistedExterior

end Papers.arxiv_2511_15113
