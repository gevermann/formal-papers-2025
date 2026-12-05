module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karol Herrera, Sebastián Higuera, Andrés
   Rubiano, "On the annihilator condition for skew PBW extensions", arXiv:2509.09220v2,
   https://arxiv.org/abs/2509.09220v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_09220.MainResults
public import PaperLib.Algebra.OreExtension.Basic
public import Mathlib.Algebra.RingQuot
public import Mathlib.RingTheory.FreeRing

/-!
# Section 4, Example 3: Bavula's Skew Bi-Quadratic Algebras

Formalization of the third family of examples in Section 4 (`\label{Examplespaper}`,
`main.tex:485–505`) of Herrera, Higuera, and Rubiano, *On the annihilator condition for skew PBW
extensions* (`arXiv:2509.09220v2`), including Bavula's skew bi-quadratic algebras (`SBQA`),
bi-quadratic algebras (`BQA`), their sharp realization as skew PBW extensions, and their Property
`(a.c.)` theorems. Case-1 counterexamples for unguarded `main.tex:497` and a concrete
noncommutative 2-generator witness over `ℚ[X]` live in
`Papers.arxiv_2509_09220.Examples.SkewBiQuadraticExamples`.

## Main declarations

* `Papers.arxiv_2509_09220.SBQRel`, `Papers.arxiv_2509_09220.SBQAlgebra`,
  `Papers.arxiv_2509_09220.sbqaRingHom`, `Papers.arxiv_2509_09220.sbqaVar`,
  `Papers.arxiv_2509_09220.sbqaLift`, `Papers.arxiv_2509_09220.HasPBWBasis`: Bavula's skew
  bi-quadratic algebra `R[x₁,…,xₙ; σ, δ, Q, A, B]` over an arbitrary unital associative ring
  `R`, its universal property, and its PBW basis condition (`main.tex:488–495`).
* `Papers.arxiv_2509_09220.BQAlgebra`, `Papers.arxiv_2509_09220.bqaRingHom`,
  `Papers.arxiv_2509_09220.bqaVar`, `Papers.arxiv_2509_09220.bqaSPBW`,
  `Papers.arxiv_2509_09220.bqaSPBW_isDerivationType`,
  `Papers.arxiv_2509_09220.bqaSPBW_isEndomorphismType`: Bavula's bi-quadratic algebra
  `R[x₁,…,xₙ; Q, A, B]` (`σᵢ = id`, `δᵢ = 0`, `main.tex:494`) and its SPBW realization of both
  derivation and endomorphism type.
* `Papers.arxiv_2509_09220.sbqaRingHom_injective`, `Papers.arxiv_2509_09220.sbqaSPBW`,
  `Papers.arxiv_2509_09220.sbqaSPBW_isBijective_iff`: sharp realization of a skew bi-quadratic
  algebra as a `SkewPBWExtension R (SBQAlgebra σ δ q a b) n` under PBW basis, injectivity of
  every `σᵢ`, and two-sided invertibility of `qᵢⱼ` for `j < i`.
* `Papers.arxiv_2509_09220.sbqa_abelianNIppTheorem_right`,
  `Papers.arxiv_2509_09220.sbqa_abelianNIppTheorem_left`,
  `Papers.arxiv_2509_09220.sbqa_sigmaRigidPPTheorem_right`,
  `Papers.arxiv_2509_09220.sbqa_sigmaRigidPPTheorem_left`,
  `Papers.arxiv_2509_09220.sbqa_bijectiveSPBWppTheorem_right`,
  `Papers.arxiv_2509_09220.sbqa_bijectiveSPBWppTheorem_left`,
  `Papers.arxiv_2509_09220.sbqa_pqBaerTheorem_right`,
  `Papers.arxiv_2509_09220.sbqa_pqBaerTheorem_left`: applications of Theorems 3.3–3.5 to skew
  bi-quadratic algebras (`main.tex:497–504`, including the sharp bijectivity hypothesis for
  Theorem 3.5).
-/

public section

namespace Papers.arxiv_2509_09220

open Ring SkewPBWExtension

universe u v

/-! ### 1. Bavula's Skew Bi-Quadratic Algebras and Universal Property -/

section SBQADefinition

variable {R : Type u} [Ring R] {n : ℕ}
  (σ : Fin n → (R →+* R))
  (δ : ∀ i : Fin n, TauCeti.SigmaDerivation (σ i).toIntAlgHom)
  (q : Fin n → Fin n → R)
  (a : Fin n → Fin n → Fin n → R)
  (b : Fin n → Fin n → R)

/-- Defining relations on `FreeRing (R ⊕ Fin n)` for Bavula's skew bi-quadratic algebra
`R[x₁,…,xₙ; σ, δ, Q, A, B]` (`main.tex:488–492`). In `main.tex:488`, the endomorphisms `σᵢ`
pairwise commute and `q i j ∈ Subring.center R` for `j < i`; the quotient ring itself is defined
without requiring these extra assumptions. -/
inductive SBQRel : FreeRing (R ⊕ Fin n) → FreeRing (R ⊕ Fin n) → Prop
  | map_one : SBQRel (FreeRing.of (Sum.inl 1)) 1
  | map_add (r s : R) :
      SBQRel (FreeRing.of (Sum.inl (r + s)))
        (FreeRing.of (Sum.inl r) + FreeRing.of (Sum.inl s))
  | map_mul (r s : R) :
      SBQRel (FreeRing.of (Sum.inl (r * s)))
        (FreeRing.of (Sum.inl r) * FreeRing.of (Sum.inl s))
  | var_mul_scalar (i : Fin n) (r : R) :
      SBQRel (FreeRing.of (Sum.inr i) * FreeRing.of (Sum.inl r))
        (FreeRing.of (Sum.inl (σ i r)) * FreeRing.of (Sum.inr i) +
          FreeRing.of (Sum.inl (δ i r)))
  | var_mul_var {i j : Fin n} (hij : j < i) :
      SBQRel (FreeRing.of (Sum.inr i) * FreeRing.of (Sum.inr j) -
          FreeRing.of (Sum.inl (q i j)) *
            (FreeRing.of (Sum.inr j) * FreeRing.of (Sum.inr i)))
        ((∑ k : Fin n, FreeRing.of (Sum.inl (a i j k)) * FreeRing.of (Sum.inr k)) +
          FreeRing.of (Sum.inl (b i j)))

/-- Bavula's skew bi-quadratic algebra `R[x₁,…,xₙ; σ, δ, Q, A, B]` (`main.tex:488–492`). -/
abbrev SBQAlgebra : Type u := RingQuot (SBQRel σ δ q a b)

/-- Canonical scalar ring homomorphism `R →+* SBQAlgebra σ δ q a b`. -/
noncomputable def sbqaRingHom : R →+* SBQAlgebra σ δ q a b where
  toFun r := RingQuot.mkRingHom (SBQRel σ δ q a b) (FreeRing.of (Sum.inl r))
  map_one' := by
    rw [RingQuot.mkRingHom_rel (SBQRel.map_one (σ := σ) (δ := δ) (q := q) (a := a) (b := b)),
      map_one]
  map_mul' r s := by
    rw [RingQuot.mkRingHom_rel (SBQRel.map_mul r s), map_mul]
  map_add' r s := by
    rw [RingQuot.mkRingHom_rel (SBQRel.map_add r s), map_add]
  map_zero' := by
    have h := RingQuot.mkRingHom_rel (SBQRel.map_add (σ := σ) (δ := δ) (q := q)
      (a := a) (b := b) 0 0)
    rw [zero_add, map_add] at h
    exact add_eq_left.mp h.symm

/-- Definitional evaluation formula for `sbqaRingHom`. -/
theorem sbqaRingHom_def (r : R) :
    sbqaRingHom σ δ q a b r = RingQuot.mkRingHom (SBQRel σ δ q a b) (FreeRing.of (Sum.inl r)) := by
  rw [sbqaRingHom]
  rfl

/-- Canonical `i`-th generator `xᵢ` in `SBQAlgebra σ δ q a b`. -/
noncomputable def sbqaVar (i : Fin n) : SBQAlgebra σ δ q a b :=
  RingQuot.mkRingHom (SBQRel σ δ q a b) (FreeRing.of (Sum.inr i))

/-- Definitional evaluation formula for `sbqaVar`. -/
theorem sbqaVar_def (i : Fin n) :
    sbqaVar σ δ q a b i = RingQuot.mkRingHom (SBQRel σ δ q a b) (FreeRing.of (Sum.inr i)) := by
  rw [sbqaVar]

variable {σ δ q a b}

/-- Variable–scalar skew commutation relation `(1)` in `SBQAlgebra σ δ q a b` (`main.tex:490`). -/
theorem sbqaVar_mul_sbqaRingHom (i : Fin n) (r : R) :
    sbqaVar σ δ q a b i * sbqaRingHom σ δ q a b r =
      sbqaRingHom σ δ q a b (σ i r) * sbqaVar σ δ q a b i +
        sbqaRingHom σ δ q a b (δ i r) := by
  have h := RingQuot.mkRingHom_rel (SBQRel.var_mul_scalar (σ := σ) (δ := δ) (q := q)
    (a := a) (b := b) i r)
  simpa only [sbqaVar_def, sbqaRingHom_def, map_mul, map_add] using h

/-- Variable–variable skew commutation relation `(2)` in `SBQAlgebra σ δ q a b` (`main.tex:491`)
for `j < i`. -/
theorem sbqaVar_mul_sbqaVar_of_lt {i j : Fin n} (hij : j < i) :
    sbqaVar σ δ q a b i * sbqaVar σ δ q a b j -
        sbqaRingHom σ δ q a b (q i j) * (sbqaVar σ δ q a b j * sbqaVar σ δ q a b i) =
      (∑ k : Fin n, sbqaRingHom σ δ q a b (a i j k) * sbqaVar σ δ q a b k) +
        sbqaRingHom σ δ q a b (b i j) := by
  have h := RingQuot.mkRingHom_rel (SBQRel.var_mul_var (σ := σ) (δ := δ) (q := q)
    (a := a) (b := b) hij)
  simpa only [sbqaVar_def, sbqaRingHom_def, map_sub, map_add, map_mul, map_sum] using h

variable (σ δ q a b)

/-- Universal mapping property of `SBQAlgebra σ δ q a b`: any ring homomorphism `f : R →+* S` and
choice of generators `x : Fin n → S` satisfying relations `(1)` and `(2)` extend to a ring
homomorphism `SBQAlgebra σ δ q a b →+* S`. -/
noncomputable def sbqaLift {S : Type v} [Ring S] (f : R →+* S) (x : Fin n → S)
    (hscalar : ∀ (i : Fin n) (r : R), x i * f r = f (σ i r) * x i + f (δ i r))
    (hvar : ∀ (i j : Fin n), j < i →
      x i * x j - f (q i j) * (x j * x i) = (∑ k : Fin n, f (a i j k) * x k) + f (b i j)) :
    SBQAlgebra σ δ q a b →+* S :=
  RingQuot.lift ⟨FreeRing.lift (Sum.elim f x), by
    rintro _ _ hrel
    cases hrel with
    | map_one => simp
    | map_add r s => simp [map_add]
    | map_mul r s => simp [map_mul]
    | var_mul_scalar i r => simpa using hscalar i r
    | var_mul_var hij => simpa [map_sum] using hvar _ _ hij⟩

/-- Definitional unfolding of `sbqaLift`. -/
theorem sbqaLift_def {S : Type v} [Ring S] (f : R →+* S) (x : Fin n → S)
    (hscalar : ∀ (i : Fin n) (r : R), x i * f r = f (σ i r) * x i + f (δ i r))
    (hvar : ∀ (i j : Fin n), j < i →
      x i * x j - f (q i j) * (x j * x i) = (∑ k : Fin n, f (a i j k) * x k) + f (b i j)) :
    sbqaLift σ δ q a b f x hscalar hvar =
      RingQuot.lift ⟨FreeRing.lift (Sum.elim f x), by
        rintro _ _ hrel
        cases hrel with
        | map_one => simp
        | map_add r s => simp [map_add]
        | map_mul r s => simp [map_mul]
        | var_mul_scalar i r => simpa using hscalar i r
        | var_mul_var hij => simpa [map_sum] using hvar _ _ hij⟩ := by
  rw [sbqaLift]

variable {σ δ q a b}

/-- `sbqaLift` restricts to `f` on `sbqaRingHom`. -/
@[simp]
theorem sbqaLift_sbqaRingHom {S : Type v} [Ring S] (f : R →+* S) (x : Fin n → S)
    (hscalar : ∀ (i : Fin n) (r : R), x i * f r = f (σ i r) * x i + f (δ i r))
    (hvar : ∀ (i j : Fin n), j < i →
      x i * x j - f (q i j) * (x j * x i) = (∑ k : Fin n, f (a i j k) * x k) + f (b i j))
    (r : R) :
    sbqaLift σ δ q a b f x hscalar hvar (sbqaRingHom σ δ q a b r) = f r := by
  rw [sbqaLift_def, sbqaRingHom_def, RingQuot.lift_mkRingHom_apply, FreeRing.lift_of, Sum.elim_inl]

/-- `sbqaLift` maps `sbqaVar i` to `x i`. -/
@[simp]
theorem sbqaLift_sbqaVar {S : Type v} [Ring S] (f : R →+* S) (x : Fin n → S)
    (hscalar : ∀ (i : Fin n) (r : R), x i * f r = f (σ i r) * x i + f (δ i r))
    (hvar : ∀ (i j : Fin n), j < i →
      x i * x j - f (q i j) * (x j * x i) = (∑ k : Fin n, f (a i j k) * x k) + f (b i j))
    (i : Fin n) :
    sbqaLift σ δ q a b f x hscalar hvar (sbqaVar σ δ q a b i) = x i := by
  rw [sbqaLift_def, sbqaVar_def, RingQuot.lift_mkRingHom_apply, FreeRing.lift_of, Sum.elim_inr]

/-- Uniqueness of ring homomorphisms out of `SBQAlgebra σ δ q a b`. -/
theorem sbqaRingHom_ext {S : Type v} [Ring S] {f g : SBQAlgebra σ δ q a b →+* S}
    (hR : ∀ r : R, f (sbqaRingHom σ δ q a b r) = g (sbqaRingHom σ δ q a b r))
    (hX : ∀ i : Fin n, f (sbqaVar σ δ q a b i) = g (sbqaVar σ δ q a b i)) : f = g := by
  apply RingQuot.ringQuot_ext
  apply FreeRing.hom_ext
  rintro (r | i)
  · simpa only [RingHom.comp_apply, ← sbqaRingHom_def] using hR r
  · simpa only [RingHom.comp_apply, ← sbqaVar_def] using hX i

variable (σ δ q a b)

/-- PBW basis property for a skew bi-quadratic algebra (`main.tex:494`): every element of
`SBQAlgebra σ δ q a b` admits a unique finite left `R`-linear expansion in the standard ordered
monomials `x₀^{α 0} * ⋯ * x_{n - 1}^{α (n - 1)}`. -/
def HasPBWBasis : Prop :=
  ∀ f : SBQAlgebra σ δ q a b, ∃! c : (Fin n → ℕ) →₀ R,
    f = c.sum (fun α r ↦
      sbqaRingHom σ δ q a b r * (List.ofFn fun i : Fin n ↦ sbqaVar σ δ q a b i ^ α i).prod)

/-- Characterization of `HasPBWBasis`. -/
theorem hasPBWBasis_iff :
    HasPBWBasis σ δ q a b ↔
      ∀ f : SBQAlgebra σ δ q a b, ∃! c : (Fin n → ℕ) →₀ R,
        f = c.sum (fun α r ↦
          sbqaRingHom σ δ q a b r * (List.ofFn fun i : Fin n ↦ sbqaVar σ δ q a b i ^ α i).prod) :=
  Iff.rfl

/-- Bavula's bi-quadratic algebra `R[x₁,…,xₙ; Q, A, B]` (`main.tex:494`), the specialization of
`SBQAlgebra` where `σᵢ = RingHom.id R` and `δᵢ = 0` for all `1 ≤ i ≤ n`. -/
abbrev BQAlgebra (q : Fin n → Fin n → R) (a : Fin n → Fin n → Fin n → R)
    (b : Fin n → Fin n → R) : Type u :=
  SBQAlgebra (fun _ : Fin n ↦ RingHom.id R) (fun _ : Fin n ↦ 0) q a b

/-- Canonical scalar ring homomorphism `R →+* BQAlgebra q a b`. -/
noncomputable abbrev bqaRingHom (q : Fin n → Fin n → R) (a : Fin n → Fin n → Fin n → R)
    (b : Fin n → Fin n → R) : R →+* BQAlgebra q a b :=
  sbqaRingHom (fun _ : Fin n ↦ RingHom.id R) (fun _ : Fin n ↦ 0) q a b

/-- Canonical `i`-th generator `xᵢ` in `BQAlgebra q a b`. -/
noncomputable abbrev bqaVar (q : Fin n → Fin n → R) (a : Fin n → Fin n → Fin n → R)
    (b : Fin n → Fin n → R) (i : Fin n) : BQAlgebra q a b :=
  sbqaVar (fun _ : Fin n ↦ RingHom.id R) (fun _ : Fin n ↦ 0) q a b i

end SBQADefinition

/-! ### 2. Sharp Realization of SBQAs and BQAs as Skew PBW Extensions -/

section SBQAToSPBW

variable {R : Type u} [Ring R] {n : ℕ}
  (σ : Fin n → (R →+* R))
  (δ : ∀ i : Fin n, TauCeti.SigmaDerivation (σ i).toIntAlgHom)
  (q : Fin n → Fin n → R)
  (a : Fin n → Fin n → Fin n → R)
  (b : Fin n → Fin n → R)

private theorem list_prod_ofFn_pow_zero (v : Fin n → SBQAlgebra σ δ q a b) :
    (List.ofFn fun i : Fin n ↦ v i ^ (0 : Fin n → ℕ) i).prod = 1 := by
  rw [List.ofFn_eq_map]
  induction (List.finRange n) with
  | nil => simp
  | cons i xs _ => simp

/-- If `SBQAlgebra σ δ q a b` has a PBW basis, then `sbqaRingHom σ δ q a b` is injective. -/
theorem sbqaRingHom_injective (hpbw : HasPBWBasis σ δ q a b) :
    Function.Injective (sbqaRingHom σ δ q a b) := by
  intro r s hrs
  have hdiff : sbqaRingHom σ δ q a b (r - s) = 0 := by
    rw [map_sub, hrs, sub_self]
  let F : (Fin n → ℕ) → R → SBQAlgebra σ δ q a b := fun α c ↦
    sbqaRingHom σ δ q a b c * (List.ofFn fun i : Fin n ↦ sbqaVar σ δ q a b i ^ α i).prod
  have h0 : (0 : SBQAlgebra σ δ q a b) = (0 : (Fin n → ℕ) →₀ R).sum F := by simp
  have hsingle : (0 : SBQAlgebra σ δ q a b) = (Finsupp.single 0 (r - s)).sum F := by
    rw [Finsupp.sum_single_index (by simp [F]), hdiff.symm]
    simp [F]
  obtain ⟨c, _, hcuniq⟩ := (hasPBWBasis_iff σ δ q a b).mp hpbw 0
  have hc0 : (0 : (Fin n → ℕ) →₀ R) = c := hcuniq 0 h0
  have hcs : Finsupp.single 0 (r - s) = c := hcuniq (Finsupp.single 0 (r - s)) hsingle
  have heq := congr_arg (fun g : (Fin n → ℕ) →₀ R ↦ g 0) (hcs.trans hc0.symm)
  simp only [Finsupp.single_eq_same, Finsupp.zero_apply] at heq
  exact sub_eq_zero.mp heq

/-- Canonical `SkewPBWExtension` structure on `SBQAlgebra σ δ q a b` under the three sharp
hypotheses: a PBW basis, injectivity of every `σᵢ`, and two-sided invertibility of `qᵢⱼ` for
`j < i`. -/
noncomputable def sbqaSPBW [Nontrivial R] (hpbw : HasPBWBasis σ δ q a b)
    (hinj : ∀ i : Fin n, Function.Injective (σ i))
    (hq : ∀ i j : Fin n, j < i → IsUnit (q i j)) :
    SkewPBWExtension R (SBQAlgebra σ δ q a b) n where
  toRingHom := sbqaRingHom σ δ q a b
  injective_toRingHom := sbqaRingHom_injective σ δ q a b hpbw
  var := sbqaVar σ δ q a b
  existsUnique_finsupp_sum := hpbw
  comm_var_scalar i r hr := by
    refine ⟨σ i r, fun h0 ↦ hr (hinj i (h0.trans (map_zero (σ i)).symm)), δ i r, ?_⟩
    rw [sbqaVar_mul_sbqaRingHom, add_sub_cancel_left]
  comm_var_var i j := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · refine ⟨q j i, (hq j i hij).ne_zero, b j i, fun k ↦ a j i k, ?_⟩
      rw [sbqaVar_mul_sbqaVar_of_lt hij, add_comm]
    · exact ⟨1, one_ne_zero, 0, fun _ ↦ 0, by simp⟩
    · let u : Rˣ := (hq i j hji).unit
      refine ⟨(↑u⁻¹ : R), u⁻¹.ne_zero, -((↑u⁻¹ : R) * b i j), fun k ↦ -((↑u⁻¹ : R) * a i j k), ?_⟩
      have hrel := congr_arg (fun z : SBQAlgebra σ δ q a b ↦ sbqaRingHom σ δ q a b (↑u⁻¹ : R) * z)
        (sbqaVar_mul_sbqaVar_of_lt hji)
      have hq1 : sbqaRingHom σ δ q a b (↑u⁻¹ : R) *
          (sbqaRingHom σ δ q a b (q i j) * (sbqaVar σ δ q a b j * sbqaVar σ δ q a b i)) =
          sbqaVar σ δ q a b j * sbqaVar σ δ q a b i := by
        rw [← mul_assoc, ← map_mul, show (↑u⁻¹ : R) * q i j = 1 from u.inv_mul, map_one, one_mul]
      rw [mul_sub, hq1] at hrel
      have hneg : sbqaVar σ δ q a b j * sbqaVar σ δ q a b i -
          sbqaRingHom σ δ q a b (↑u⁻¹ : R) * (sbqaVar σ δ q a b i * sbqaVar σ δ q a b j) =
          -(sbqaRingHom σ δ q a b (↑u⁻¹ : R) *
            ((∑ k : Fin n, sbqaRingHom σ δ q a b (a i j k) * sbqaVar σ δ q a b k) +
              sbqaRingHom σ δ q a b (b i j))) := by
        rw [← hrel, neg_sub]
      rw [hneg, mul_add, Finset.mul_sum, neg_add, ← Finset.sum_neg_distrib]
      simp only [← mul_assoc, ← map_mul, ← map_neg, ← neg_mul]
      exact add_comm _ _

/-- The scalar ring homomorphism of `sbqaSPBW` is `sbqaRingHom`. -/
@[simp]
theorem sbqaSPBW_toRingHom [Nontrivial R] (hpbw : HasPBWBasis σ δ q a b)
    (hinj : ∀ i : Fin n, Function.Injective (σ i))
    (hq : ∀ i j : Fin n, j < i → IsUnit (q i j)) :
    (sbqaSPBW σ δ q a b hpbw hinj hq).toRingHom = sbqaRingHom σ δ q a b := by
  rw [sbqaSPBW]

/-- The `i`-th indeterminate of `sbqaSPBW` is `sbqaVar i`. -/
@[simp]
theorem sbqaSPBW_var [Nontrivial R] (hpbw : HasPBWBasis σ δ q a b)
    (hinj : ∀ i : Fin n, Function.Injective (σ i))
    (hq : ∀ i j : Fin n, j < i → IsUnit (q i j)) (i : Fin n) :
    (sbqaSPBW σ δ q a b hpbw hinj hq).var i = sbqaVar σ δ q a b i := by
  rw [sbqaSPBW]

/-- The `i`-th structure endomorphism of `sbqaSPBW` is `σ i`. -/
@[simp]
theorem sbqaSPBW_sigma [Nontrivial R] (hpbw : HasPBWBasis σ δ q a b)
    (hinj : ∀ i : Fin n, Function.Injective (σ i))
    (hq : ∀ i j : Fin n, j < i → IsUnit (q i j)) (i : Fin n) :
    (sbqaSPBW σ δ q a b hpbw hinj hq).sigma i = σ i := by
  refine ((sbqaSPBW σ δ q a b hpbw hinj hq).sigma_delta_unique i (σ i) (fun r ↦ δ i r)
    fun r ↦ ?_).1.symm
  simpa using sbqaVar_mul_sbqaRingHom i r

/-- The `i`-th skew derivation of `sbqaSPBW` is `δ i`. -/
@[simp]
theorem sbqaSPBW_delta [Nontrivial R] (hpbw : HasPBWBasis σ δ q a b)
    (hinj : ∀ i : Fin n, Function.Injective (σ i))
    (hq : ∀ i j : Fin n, j < i → IsUnit (q i j)) (i : Fin n) :
    (sbqaSPBW σ δ q a b hpbw hinj hq).delta i = (δ i).toLinearMap.toAddMonoidHom := by
  ext r
  exact ((sbqaSPBW σ δ q a b hpbw hinj hq).sigma_delta_unique i (σ i) (fun s ↦ δ i s)
    fun s ↦ by simpa using sbqaVar_mul_sbqaRingHom i s).2 r |>.symm

/-- Pointwise evaluation of `(sbqaSPBW ...).delta i`. -/
theorem sbqaSPBW_delta_apply [Nontrivial R] (hpbw : HasPBWBasis σ δ q a b)
    (hinj : ∀ i : Fin n, Function.Injective (σ i))
    (hq : ∀ i j : Fin n, j < i → IsUnit (q i j)) (i : Fin n) (r : R) :
    (sbqaSPBW σ δ q a b hpbw hinj hq).delta i r = δ i r := by
  rw [sbqaSPBW_delta]
  rfl

private theorem pair_ne_zero {n : ℕ} (i j : Fin n) :
    (Pi.single i 1 + Pi.single j 1 : Fin n → ℕ) ≠ 0 := by
  intro h
  have := congr_fun h i
  simp at this

private theorem pair_ne_single {n : ℕ} (i j k : Fin n) :
    (Pi.single i 1 + Pi.single j 1 : Fin n → ℕ) ≠ Pi.single k 1 := by
  intro h
  rcases eq_or_ne k i with rfl | hki
  · rcases eq_or_ne k j with rfl | hkj
    · have h0 := congr_fun h k
      simp at h0
    · have hj := congr_fun h j
      simp [hkj] at hj
  · have hi := congr_fun h i
    simp [Ne.symm hki] at hi

/-- For `i < j`, the commutation coefficient `(sbqaSPBW ...).commCoeff i j` equals `q j i`. -/
theorem sbqaSPBW_commCoeff_of_lt [Nontrivial R] (hpbw : HasPBWBasis σ δ q a b)
    (hinj : ∀ i : Fin n, Function.Injective (σ i))
    (hq : ∀ i j : Fin n, j < i → IsUnit (q i j)) {i j : Fin n} (hij : i < j) :
    (sbqaSPBW σ δ q a b hpbw hinj hq).commCoeff i j = q j i := by
  let E := sbqaSPBW σ δ q a b hpbw hinj hq
  have hrel : E.var j * E.var i =
      E.toRingHom (q j i) * E.monomial (Pi.single i 1 + Pi.single j 1) +
        (∑ k : Fin n, E.toRingHom (a j i k) * E.var k) + E.toRingHom (b j i) := by
    rw [E.monomial_pair_of_lt hij]
    simpa [E, add_assoc] using eq_add_of_sub_eq' (sbqaVar_mul_sbqaVar_of_lt hij)
  have hc := congr_arg (fun z : SBQAlgebra σ δ q a b ↦ E.coeff z (Pi.single i 1 + Pi.single j 1))
    hrel
  rw [← E.commCoeff_def i j, E.coeff_add, E.coeff_add, E.coeff_finset_sum] at hc
  have hsum0 : (∑ k : Fin n, E.coeff (E.toRingHom (a j i k) * E.var k))
      (Pi.single i 1 + Pi.single j 1) = 0 := by
    have hpt : (∑ k : Fin n, E.coeff (E.toRingHom (a j i k) * E.var k))
        (Pi.single i 1 + Pi.single j 1) =
        ∑ k : Fin n, E.coeff (E.toRingHom (a j i k) * E.var k) (Pi.single i 1 + Pi.single j 1) := by
      induction (Finset.univ : Finset (Fin n)) using Finset.induction with
      | empty => simp
      | insert k s hk ih => simp [hk]
    rw [hpt]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [← E.monomial_single_one k, E.coeff_toRingHom_mul_monomial,
      Finsupp.single_eq_of_ne (pair_ne_single i j k)]
  simp only [Finsupp.coe_add, Pi.add_apply, E.coeff_toRingHom_mul_monomial, E.coeff_toRingHom,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne (pair_ne_zero i j)] at hc
  rw [hsum0, add_zero, add_zero] at hc
  exact hc

/-- `sbqaSPBW` is bijective if and only if every `σ i` is bijective. -/
theorem sbqaSPBW_isBijective_iff [Nontrivial R] (hpbw : HasPBWBasis σ δ q a b)
    (hinj : ∀ i : Fin n, Function.Injective (σ i))
    (hq : ∀ i j : Fin n, j < i → IsUnit (q i j)) :
    (sbqaSPBW σ δ q a b hpbw hinj hq).IsBijective ↔ ∀ i : Fin n, Function.Bijective (σ i) := by
  rw [SkewPBWExtension.isBijective_iff]
  refine ⟨fun ⟨hs, _⟩ i ↦ by simpa using hs i, fun hs ↦ ⟨fun i ↦ by simpa using hs i, ?_⟩⟩
  intro i j hij
  rw [sbqaSPBW_commCoeff_of_lt σ δ q a b hpbw hinj hq hij]
  exact hq j i hij

/-- Single-index characterization of `IsSigmaCompatible` for `sbqaSPBW`. -/
theorem sbqaSPBW_isSigmaCompatible_iff [Nontrivial R] (hpbw : HasPBWBasis σ δ q a b)
    (hinj : ∀ i : Fin n, Function.Injective (σ i))
    (hq : ∀ i j : Fin n, j < i → IsUnit (q i j)) :
    (sbqaSPBW σ δ q a b hpbw hinj hq).IsSigmaCompatible ↔
      ∀ (r s : R) (i : Fin n), r * σ i s = 0 ↔ r * s = 0 := by
  rw [SkewPBWExtension.isSigmaCompatible_iff_forall_index]
  simp only [sbqaSPBW_sigma]

/-- Single-index characterization of `IsDeltaCompatible` for `sbqaSPBW`. -/
theorem sbqaSPBW_isDeltaCompatible_iff [Nontrivial R] (hpbw : HasPBWBasis σ δ q a b)
    (hinj : ∀ i : Fin n, Function.Injective (σ i))
    (hq : ∀ i j : Fin n, j < i → IsUnit (q i j)) :
    (sbqaSPBW σ δ q a b hpbw hinj hq).IsDeltaCompatible ↔
      ∀ (r s : R) (i : Fin n), r * s = 0 → r * δ i s = 0 := by
  rw [SkewPBWExtension.isDeltaCompatible_iff_forall_index]
  simp only [sbqaSPBW_delta_apply]

/-- Single-index characterization of `IsSigmaDeltaCompatible` for `sbqaSPBW`. -/
theorem sbqaSPBW_isSigmaDeltaCompatible_iff [Nontrivial R] (hpbw : HasPBWBasis σ δ q a b)
    (hinj : ∀ i : Fin n, Function.Injective (σ i))
    (hq : ∀ i j : Fin n, j < i → IsUnit (q i j)) :
    (sbqaSPBW σ δ q a b hpbw hinj hq).IsSigmaDeltaCompatible ↔
      (∀ (r s : R) (i : Fin n), r * σ i s = 0 ↔ r * s = 0) ∧
        (∀ (r s : R) (i : Fin n), r * s = 0 → r * δ i s = 0) := by
  rw [SkewPBWExtension.isSigmaDeltaCompatible_iff, sbqaSPBW_isSigmaCompatible_iff,
    sbqaSPBW_isDeltaCompatible_iff]

/-- Single-index characterization of `IsSigmaRigid` for `sbqaSPBW` when `n > 0`. -/
theorem sbqaSPBW_isSigmaRigid_iff [Nontrivial R] [NeZero n] (hpbw : HasPBWBasis σ δ q a b)
    (hinj : ∀ i : Fin n, Function.Injective (σ i))
    (hq : ∀ i j : Fin n, j < i → IsUnit (q i j)) :
    (sbqaSPBW σ δ q a b hpbw hinj hq).IsSigmaRigid ↔
      ∀ (r : R) (i : Fin n), r * σ i r = 0 → r = 0 := by
  rw [SkewPBWExtension.isSigmaRigid_iff_forall_index]
  simp only [sbqaSPBW_sigma]

/-- Canonical `SkewPBWExtension` structure on a bi-quadratic algebra `BQAlgebra q a b`
(`main.tex:494`) under a PBW basis and two-sided invertibility of `qᵢⱼ` for `j < i`. -/
noncomputable def bqaSPBW [Nontrivial R] {q : Fin n → Fin n → R}
    {a : Fin n → Fin n → Fin n → R} {b : Fin n → Fin n → R}
    (hpbw : HasPBWBasis (fun _ : Fin n ↦ RingHom.id R) (fun _ : Fin n ↦ 0) q a b)
    (hq : ∀ i j : Fin n, j < i → IsUnit (q i j)) :
    SkewPBWExtension R (BQAlgebra q a b) n :=
  sbqaSPBW _ _ q a b hpbw (fun _ ↦ Function.injective_id) hq

/-- Every bi-quadratic algebra SPBW extension `bqaSPBW hpbw hq` is of derivation type
(`σᵢ = RingHom.id R` for all `i : Fin n`). -/
theorem bqaSPBW_isDerivationType [Nontrivial R] {q : Fin n → Fin n → R}
    {a : Fin n → Fin n → Fin n → R} {b : Fin n → Fin n → R}
    (hpbw : HasPBWBasis (fun _ : Fin n ↦ RingHom.id R) (fun _ : Fin n ↦ 0) q a b)
    (hq : ∀ i j : Fin n, j < i → IsUnit (q i j)) :
    (bqaSPBW hpbw hq).IsDerivationType := by
  rw [SkewPBWExtension.isDerivationType_def]
  intro i
  rw [bqaSPBW, sbqaSPBW_sigma]

/-- Every bi-quadratic algebra SPBW extension `bqaSPBW hpbw hq` is of endomorphism type
(`δᵢ = 0` for all `i : Fin n`). -/
theorem bqaSPBW_isEndomorphismType [Nontrivial R] {q : Fin n → Fin n → R}
    {a : Fin n → Fin n → Fin n → R} {b : Fin n → Fin n → R}
    (hpbw : HasPBWBasis (fun _ : Fin n ↦ RingHom.id R) (fun _ : Fin n ↦ 0) q a b)
    (hq : ∀ i j : Fin n, j < i → IsUnit (q i j)) :
    (bqaSPBW hpbw hq).IsEndomorphismType := by
  rw [SkewPBWExtension.isEndomorphismType_def]
  intro i
  rw [bqaSPBW, sbqaSPBW_delta]
  rfl

end SBQAToSPBW

/-! ### 3. Property `(a.c.)` Theorems for Skew Bi-Quadratic Algebras (`main.tex:497–504`) -/

section SBQAPropertyAC

variable {R : Type u} [Ring R] [Nontrivial R] {n : ℕ}
  (σ : Fin n → (R →+* R))
  (δ : ∀ i : Fin n, TauCeti.SigmaDerivation (σ i).toIntAlgHom)
  (q : Fin n → Fin n → R)
  (a : Fin n → Fin n → Fin n → R)
  (b : Fin n → Fin n → R)

/-- **SBQA Theorem 3.3 (right, `main.tex:497–499`)**: if `R` is an abelian right p.p. ring and
`(Σ, Δ)`-compatible with respect to `sbqaSPBW`, then `SBQAlgebra σ δ q a b` satisfies right
Property `(a.c.)`. (Condition `(SA1)` holds automatically since abelian right p.p. rings are
reduced, hence `Σ`-rigid.) -/
theorem sbqa_abelianNIppTheorem_right
    (hpbw : HasPBWBasis σ δ q a b) (hinj : ∀ i : Fin n, Function.Injective (σ i))
    (hq : ∀ i j : Fin n, j < i → IsUnit (q i j))
    (hE : (sbqaSPBW σ δ q a b hpbw hinj hq).IsSigmaDeltaCompatible)
    [IsIdempotentCentral R] [IsRightPP R] :
    HasRightAnnihilatorCondition (SBQAlgebra σ δ q a b) := by
  let E := sbqaSPBW σ δ q a b hpbw hinj hq
  have : IsReduced R := IsRightPP.isReduced_of_isIdempotentCentral
  have hrig : E.IsSigmaRigid := hE.isSigmaRigid_of_isReduced
  exact abelianNIppTheorem_right E hE hrig.isSA1

/-- **SBQA Theorem 3.3 (left, `main.tex:497–499`)**: left-sided counterpart to
`sbqa_abelianNIppTheorem_right`. -/
theorem sbqa_abelianNIppTheorem_left
    (hpbw : HasPBWBasis σ δ q a b) (hinj : ∀ i : Fin n, Function.Injective (σ i))
    (hq : ∀ i j : Fin n, j < i → IsUnit (q i j))
    (hE : (sbqaSPBW σ δ q a b hpbw hinj hq).IsSigmaDeltaCompatible)
    [IsIdempotentCentral R] [IsLeftPP R] :
    HasLeftAnnihilatorCondition (SBQAlgebra σ δ q a b) := by
  let E := sbqaSPBW σ δ q a b hpbw hinj hq
  have : IsReduced R := IsLeftPP.isReduced_of_isIdempotentCentral
  have hrig : E.IsSigmaRigid := hE.isSigmaRigid_of_isReduced
  exact abelianNIppTheorem_left E hE hrig.isSA1

/-- Sharper form of SBQA Theorem 3.4 (right) without requiring bijectivity of `σᵢ`. -/
theorem sbqa_sigmaRigidPPTheorem_right
    (hpbw : HasPBWBasis σ δ q a b) (hinj : ∀ i : Fin n, Function.Injective (σ i))
    (hq : ∀ i j : Fin n, j < i → IsUnit (q i j))
    (hRig : (sbqaSPBW σ δ q a b hpbw hinj hq).IsSigmaRigid)
    [IsIdempotentCentral R] [IsRightPP R] :
    HasRightAnnihilatorCondition (SBQAlgebra σ δ q a b) :=
  sigmaRigidPPTheorem_right (sbqaSPBW σ δ q a b hpbw hinj hq) hRig

/-- Sharper form of SBQA Theorem 3.4 (left) without requiring bijectivity of `σᵢ`. -/
theorem sbqa_sigmaRigidPPTheorem_left
    (hpbw : HasPBWBasis σ δ q a b) (hinj : ∀ i : Fin n, Function.Injective (σ i))
    (hq : ∀ i j : Fin n, j < i → IsUnit (q i j))
    (hRig : (sbqaSPBW σ δ q a b hpbw hinj hq).IsSigmaRigid)
    [IsIdempotentCentral R] [IsLeftPP R] :
    HasLeftAnnihilatorCondition (SBQAlgebra σ δ q a b) :=
  sigmaRigidPPTheorem_left (sbqaSPBW σ δ q a b hpbw hinj hq) hRig

/-- **SBQA Theorem 3.4 (right, `main.tex:500–501`)**: if every `σᵢ` is bijective, `qᵢⱼ` is a
unit for `j < i`, `sbqaSPBW` is `Σ`-rigid, and `R` is an abelian right p.p. ring, then
`SBQAlgebra σ δ q a b` satisfies right Property `(a.c.)`. -/
theorem sbqa_bijectiveSPBWppTheorem_right
    (hpbw : HasPBWBasis σ δ q a b) (hbij : ∀ i : Fin n, Function.Bijective (σ i))
    (hq : ∀ i j : Fin n, j < i → IsUnit (q i j))
    (hRig : (sbqaSPBW σ δ q a b hpbw (fun i ↦ (hbij i).injective) hq).IsSigmaRigid)
    [IsIdempotentCentral R] [IsRightPP R] :
    HasRightAnnihilatorCondition (SBQAlgebra σ δ q a b) :=
  bijectiveSPBWppTheorem_right _ ((sbqaSPBW_isBijective_iff σ δ q a b hpbw
    (fun i ↦ (hbij i).injective) hq).mpr hbij) hRig

/-- **SBQA Theorem 3.4 (left, `main.tex:500–501`)**: left-sided counterpart to
`sbqa_bijectiveSPBWppTheorem_right`. -/
theorem sbqa_bijectiveSPBWppTheorem_left
    (hpbw : HasPBWBasis σ δ q a b) (hbij : ∀ i : Fin n, Function.Bijective (σ i))
    (hq : ∀ i j : Fin n, j < i → IsUnit (q i j))
    (hRig : (sbqaSPBW σ δ q a b hpbw (fun i ↦ (hbij i).injective) hq).IsSigmaRigid)
    [IsIdempotentCentral R] [IsLeftPP R] :
    HasLeftAnnihilatorCondition (SBQAlgebra σ δ q a b) :=
  bijectiveSPBWppTheorem_left _ ((sbqaSPBW_isBijective_iff σ δ q a b hpbw
    (fun i ↦ (hbij i).injective) hq).mpr hbij) hRig

/-- **SBQA Theorem 3.5 (right, `main.tex:502–504`, sharp repair adding bijectivity)**: if every
`σᵢ` is bijective, `qᵢⱼ` is a unit for `j < i`, and `R` is `(Σ, Δ)`-compatible and right
p.q.-Baer, then `SBQAlgebra σ δ q a b` satisfies right Property `(a.c.)`. -/
theorem sbqa_pqBaerTheorem_right
    (hpbw : HasPBWBasis σ δ q a b) (hbij : ∀ i : Fin n, Function.Bijective (σ i))
    (hq : ∀ i j : Fin n, j < i → IsUnit (q i j))
    (hE : (sbqaSPBW σ δ q a b hpbw (fun i ↦ (hbij i).injective) hq).IsSigmaDeltaCompatible)
    [IsRightPQBaer R] :
    HasRightAnnihilatorCondition (SBQAlgebra σ δ q a b) :=
  pqBaerTheorem_right _ ((sbqaSPBW_isBijective_iff σ δ q a b hpbw
    (fun i ↦ (hbij i).injective) hq).mpr hbij) hE

/-- **SBQA Theorem 3.5 (left, `main.tex:502–504`, sharp repair adding bijectivity)**: left-sided
counterpart to `sbqa_pqBaerTheorem_right`. -/
theorem sbqa_pqBaerTheorem_left
    (hpbw : HasPBWBasis σ δ q a b) (hbij : ∀ i : Fin n, Function.Bijective (σ i))
    (hq : ∀ i j : Fin n, j < i → IsUnit (q i j))
    (hE : (sbqaSPBW σ δ q a b hpbw (fun i ↦ (hbij i).injective) hq).IsSigmaDeltaCompatible)
    [IsLeftPQBaer R] :
    HasLeftAnnihilatorCondition (SBQAlgebra σ δ q a b) :=
  pqBaerTheorem_left _ ((sbqaSPBW_isBijective_iff σ δ q a b hpbw
    (fun i ↦ (hbij i).injective) hq).mpr hbij) hE

end SBQAPropertyAC

end Papers.arxiv_2509_09220
