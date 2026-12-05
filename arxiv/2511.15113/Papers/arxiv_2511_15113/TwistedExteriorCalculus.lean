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

public import Papers.arxiv_2511_15113.IntegrableCriteria
public import Papers.arxiv_2511_15113.TwistedExteriorAlgebra

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Twisted Exterior Differential Calculus on Quantum Affine Space

This module formalizes under standard Lean axioms the `n`-dimensional twisted exterior
differential calculus `twistedExteriorCalculus` over `QuantumAffineSpace q` for any
multiplicatively antisymmetric parameter matrix `q`: skew partial derivatives `skewPartial` and
their twisted Leibniz and commutation laws, the exterior differential `exteriorDiff` and its
differential graded algebra and left-density properties, connectedness in characteristic zero,
the top-degree volume form `topVolumeForm` and its Nakayama automorphism `scaleAut q hq univ`,
explicit Grassmann dual bases (`dualBasis_twistedExteriorCalculus`), integrability and
projectivity of differential form modules (`isIntegrable_twistedExteriorCalculus`), and explicit
witnesses that the twisted wedge product is not graded commutative.

## Main declarations

- `Papers.arxiv_2511_15113.skewPartial`, `Papers.arxiv_2511_15113.skewPartial_basis`,
  `Papers.arxiv_2511_15113.skewPartial_gen`, `Papers.arxiv_2511_15113.skewPartial_mul`,
  `Papers.arxiv_2511_15113.skewPartial_comm_of_lt`: skew partial derivatives on
  `QuantumAffineSpace q`, twisted Leibniz rule, and `q`-commutation.
- `Papers.arxiv_2511_15113.exteriorDiff`,
  `Papers.arxiv_2511_15113.isDifferentialGradedAlgebra_exteriorDiff`,
  `Papers.arxiv_2511_15113.twistedExteriorCalculus`: exterior differential and bundled
  differential calculus on `QuantumAffineSpace q`.
- `Papers.arxiv_2511_15113.topVolumeForm`,
  `Papers.arxiv_2511_15113.hasDimension_twistedExteriorCalculus`,
  `Papers.arxiv_2511_15113.isConnected_twistedExteriorCalculus`,
  `Papers.arxiv_2511_15113.isVolumeForm_topVolumeForm`,
  `Papers.arxiv_2511_15113.volumeRightProj_topVolumeForm_apply`,
  `Papers.arxiv_2511_15113.volumeAut_topVolumeForm`: dimension `n`, connectedness in
  characteristic zero, top volume form, right volume projection, and Nakayama automorphism.
- `Papers.arxiv_2511_15113.TwistedDualIndex`, `Papers.arxiv_2511_15113.twistedOmegaFam`,
  `Papers.arxiv_2511_15113.twistedOmegaBarFam`,
  `Papers.arxiv_2511_15113.dualBasis_twistedExteriorCalculus`,
  `Papers.arxiv_2511_15113.isIntegrable_and_projective_twistedExteriorCalculus`,
  `Papers.arxiv_2511_15113.isIntegrable_twistedExteriorCalculus`: Grassmann dual bases,
  projectivity of form bimodules, and integrability of `twistedExteriorCalculus`.
- `Papers.arxiv_2511_15113.not_gradedCommutative_twistedExterior`,
  `Papers.arxiv_2511_15113.not_gradedCommutative_twistedExteriorCalculus`: non-graded-commutative
  wedge-product witnesses over `ℚ`.

## Source correspondence

- `main.tex` (`arXiv:2511.15113v1`):
  - Section 2.1 (`lines 192–194`): `not_gradedCommutative_twistedExterior`,
    `not_gradedCommutative_twistedExteriorCalculus`.
  - Section 3 (`\label{Theo1}`, `lines 612–715`):
    `skewPartial`, `skewPartial_mul`, `skewPartial_comm_of_lt`, `exteriorDiff`,
    `isDifferentialGradedAlgebra_exteriorDiff`, `twistedExteriorCalculus`,
    `hasDimension_twistedExteriorCalculus`, `isConnected_twistedExteriorCalculus`,
    `topVolumeForm`, `isVolumeForm_topVolumeForm`, `volumeAut_topVolumeForm`,
    `dualBasis_twistedExteriorCalculus`, `isIntegrable_twistedExteriorCalculus`.

## Formalization Notes

None in this module.
-/

public section

open MulOpposite
open scoped DirectSum Matrix

namespace Papers.arxiv_2511_15113

attribute [local instance] DifferentialCalculus.instRing DifferentialCalculus.instAlgebra
section SkewPartialsAndDiff
variable {k : Type*} [CommRing k] {n : ℕ}

private lemma basisForm_eq_mkForm (q : Matrix (Fin n) (Fin n) k) (I : Finset (Fin n)) :
    TwistedExteriorAlgebra.basisForm q I = TwistedExteriorAlgebra.mkForm q I 1 :=
  TwistedExteriorAlgebra.ext <| funext fun _ ↦ by simp

/-- Skew partial derivative `∂_i` on `QuantumAffineSpace q`, sending
`basis α ↦ ((α i : k) * ∏ r < i, q i r ^ α r) • basis (Function.update α i (α i - 1))`. -/
noncomputable def skewPartial (q : Matrix (Fin n) (Fin n) k) (i : Fin n) :
    QuantumAffineSpace q →ₗ[k] QuantumAffineSpace q :=
  (QuantumAffineSpace.basisMonomials q).constr k fun α ↦
    ((α i : k) * ∏ r ∈ Finset.univ.filter (· < i), q i r ^ α r) •
      QuantumAffineSpace.basis (Function.update α i (α i - 1))

/-- Action of `skewPartial q i` on a PBW basis monomial `QuantumAffineSpace.basis α`. -/
theorem skewPartial_basis (q : Matrix (Fin n) (Fin n) k) (i : Fin n) (α : Fin n → ℕ) :
    skewPartial q i (QuantumAffineSpace.basis α) =
      ((α i : k) * ∏ r ∈ Finset.univ.filter (· < i), q i r ^ α r) •
        QuantumAffineSpace.basis (Function.update α i (α i - 1)) := by
  rw [skewPartial, ← QuantumAffineSpace.basisMonomials_apply q α]
  exact (QuantumAffineSpace.basisMonomials q).constr_basis k _ α

/-- Generator evaluation `skewPartial q i (gen j) = if i = j then 1 else 0`. -/
@[simp, grind =] theorem skewPartial_gen (q : Matrix (Fin n) (Fin n) k) (i j : Fin n) :
    skewPartial q i (QuantumAffineSpace.gen j) = if i = j then 1 else 0 := by
  rw [QuantumAffineSpace.gen_def, skewPartial_basis]
  by_cases hij : i = j
  · subst hij
    have hprod : (∏ r ∈ Finset.univ.filter (· < i),
        q i r ^ ((Pi.single i (1 : ℕ) : Fin n → ℕ) r)) = 1 :=
      Finset.prod_eq_one fun r hr ↦ by
        simp [Pi.single_eq_of_ne (ne_of_lt (Finset.mem_filter.mp hr).2)]
    have hupd : Function.update (Pi.single i (1 : ℕ) : Fin n → ℕ) i 0 = 0 := by
      ext r; by_cases hri : r = i
      · subst hri; simp
      · simp [hri]
    simp [hprod, hupd]
  · simp [hij]

private lemma mulFactor_update_left_mul (q : Matrix (Fin n) (Fin n) k) (i : Fin n)
    (α β : Fin n → ℕ) (hα : 1 ≤ α i) :
    QuantumAffineSpace.mulFactor q (Function.update α i (α i - 1)) β *
      (∏ r ∈ Finset.univ.filter (· < i), q r i ^ β r) = QuantumAffineSpace.mulFactor q α β := by
  rw [QuantumAffineSpace.mulFactor_def, QuantumAffineSpace.mulFactor_def]
  have hsplit : ∀ a : Fin n,
      (∏ b ∈ Finset.univ.filter (a < ·), q a b ^ (Function.update α i (α i - 1) b * β a)) *
        (if a < i then q a i ^ β a else 1) =
        ∏ b ∈ Finset.univ.filter (a < ·), q a b ^ (α b * β a) := fun a ↦ by
    by_cases hai : a < i
    · simp only [hai, ↓reduceIte]
      have himem : i ∈ Finset.univ.filter (a < ·) := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hai⟩
      rw [← Finset.mul_prod_erase _ _ himem, ← Finset.mul_prod_erase _ _ himem,
        Finset.prod_congr rfl fun x hx ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hx).1],
        Function.update_self, show α i * β a = (α i - 1) * β a + β a by
          conv_lhs => rw [← Nat.sub_add_cancel hα, add_mul, one_mul], pow_add]
      ring
    · simp only [hai, ↓reduceIte, mul_one]
      exact Finset.prod_congr rfl fun b hb ↦ by
        have hbi : b ≠ i := fun h ↦ hai (h ▸ (Finset.mem_filter.mp hb).2)
        rw [Function.update_of_ne hbi]
  calc _ = (∏ a : Fin n, ∏ b ∈ Finset.univ.filter (a < ·),
            q a b ^ (Function.update α i (α i - 1) b * β a)) *
          ∏ a : Fin n, if a < i then q a i ^ β a else 1 := by
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    _ = ∏ a : Fin n, ((∏ b ∈ Finset.univ.filter (a < ·),
          q a b ^ (Function.update α i (α i - 1) b * β a)) *
          if a < i then q a i ^ β a else 1) := Finset.prod_mul_distrib.symm
    _ = _ := Finset.prod_congr rfl fun a _ ↦ hsplit a

private lemma mulFactor_update_right_mul (q : Matrix (Fin n) (Fin n) k) (i : Fin n)
    (α β : Fin n → ℕ) (hβ : 1 ≤ β i) :
    (∏ b ∈ Finset.univ.filter (i < ·), q i b ^ α b) *
      QuantumAffineSpace.mulFactor q α (Function.update β i (β i - 1)) =
      QuantumAffineSpace.mulFactor q α β := by
  rw [QuantumAffineSpace.mulFactor_def, QuantumAffineSpace.mulFactor_def,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    Finset.prod_congr rfl fun x hx ↦ Finset.prod_congr rfl fun _ _ ↦ by
      rw [Function.update_of_ne (Finset.mem_erase.mp hx).1],
    Function.update_self, ← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1; exact Finset.prod_congr rfl fun b _ ↦ by
    rw [show α b * β i = α b + α b * (β i - 1) by
      conv_lhs => rw [← Nat.sub_add_cancel hβ, mul_add, mul_one, add_comm], pow_add]

/-- Twisted Leibniz rule for `skewPartial` under `q.IsMultAntisymmetric` under standard Lean
axioms. -/
theorem skewPartial_mul {q : Matrix (Fin n) (Fin n) k} (hq : q.IsMultAntisymmetric)
    (i : Fin n) (f g : QuantumAffineSpace q) :
    skewPartial q i (f * g) =
      skewPartial q i f * g + scaleAut q hq {i} f * skewPartial q i g := by
  have hbasis : ∀ α β : Fin n → ℕ,
      skewPartial q i (QuantumAffineSpace.basis α * QuantumAffineSpace.basis β) =
        skewPartial q i (QuantumAffineSpace.basis α) * QuantumAffineSpace.basis β +
          scaleAut q hq {i} (QuantumAffineSpace.basis α) *
            skewPartial q i (QuantumAffineSpace.basis β) := fun α β ↦ by
    rw [QuantumAffineSpace.basis_mul_basis, map_smul, skewPartial_basis, skewPartial_basis,
      skewPartial_basis, scaleAut_basis, smul_mul_assoc, QuantumAffineSpace.basis_mul_basis,
      smul_mul_smul_comm, QuantumAffineSpace.basis_mul_basis, smul_smul, smul_smul, smul_smul]
    have hP : (∏ r ∈ Finset.univ.filter (· < i), q i r ^ (α + β) r) =
        (∏ r ∈ Finset.univ.filter (· < i), q i r ^ α r) *
          (∏ r ∈ Finset.univ.filter (· < i), q i r ^ β r) := by
      simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
    rw [show (((α + β) i : ℕ) : k) = (α i : k) + (β i : k) by simp, add_mul, mul_add, add_smul]
    congr 1
    · by_cases hα0 : α i = 0
      · simp [hα0]
      · rw [show Function.update (α + β) i ((α + β) i - 1) =
            Function.update α i (α i - 1) + β by
          ext r; by_cases h : r = i
          · subst h; simp only [Function.update_self, Pi.add_apply]; omega
          · simp [h]]
        congr 1
        have hswap : (∏ r ∈ Finset.univ.filter (· < i), q i r ^ β r) *
            (∏ r ∈ Finset.univ.filter (· < i), q r i ^ β r) = 1 := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_eq_one fun r _ ↦ by rw [← mul_pow, hq.mul_swap i r, one_pow]
        rw [hP, ← mulFactor_update_left_mul q i α β (Nat.pos_of_ne_zero hα0)]
        calc _ = ((α i : k) * (∏ r ∈ Finset.univ.filter (· < i), q i r ^ α r) *
                QuantumAffineSpace.mulFactor q (Function.update α i (α i - 1)) β) *
                ((∏ r ∈ Finset.univ.filter (· < i), q i r ^ β r) *
                  ∏ r ∈ Finset.univ.filter (· < i), q r i ^ β r) := by ring
          _ = _ := by rw [hswap, mul_one]
    · by_cases hβ0 : β i = 0
      · simp [hβ0]
      · rw [show Function.update (α + β) i ((α + β) i - 1) =
            α + Function.update β i (β i - 1) by
          ext r; by_cases h : r = i
          · subst h; simp only [Function.update_self, Pi.add_apply]; omega
          · simp [h]]
        congr 1
        have hfull : (∏ r : Fin n, (∏ j ∈ ({i} : Finset (Fin n)), q j r) ^ α r) =
            (∏ r ∈ Finset.univ.filter (· < i), q i r ^ α r) *
              (∏ r ∈ Finset.univ.filter (i < ·), q i r ^ α r) := by
          simp only [Finset.prod_singleton]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hq.diag i, one_pow,
            one_mul]
          have hun : Finset.univ.erase i =
              Finset.univ.filter (· < i) ∪ Finset.univ.filter (i < ·) := by
            ext r; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
              Finset.mem_filter, true_and]; exact ne_iff_lt_or_gt
          rw [hun, Finset.prod_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2)]
        rw [hfull, hP, ← mulFactor_update_right_mul q i α β (Nat.pos_of_ne_zero hβ0)]; ring
  refine QuantumAffineSpace.induction_on f (by simp) (fun α r₁ ↦ ?_)
    (fun _ _ h1 h2 ↦ by rw [add_mul, map_add, map_add, add_mul, map_add, add_mul, h1, h2]; abel)
  refine QuantumAffineSpace.induction_on g (by simp) (fun β r₂ ↦ ?_)
    (fun _ _ h1 h2 ↦ by rw [mul_add, map_add, mul_add, map_add, mul_add, h1, h2]; abel)
  rw [smul_mul_smul_comm, map_smul, map_smul, map_smul, map_smul, smul_mul_smul_comm,
    smul_mul_smul_comm, ← smul_add, hbasis α β]

/-- Skew commutation `skewPartial q j (skewPartial q i f) =
q i j • skewPartial q i (skewPartial q j f)` whenever `j < i`, under standard Lean axioms. -/
theorem skewPartial_comm_of_lt (q : Matrix (Fin n) (Fin n) k) {i j : Fin n} (hji : j < i)
    (f : QuantumAffineSpace q) :
    skewPartial q j (skewPartial q i f) = q i j • skewPartial q i (skewPartial q j f) := by
  refine QuantumAffineSpace.induction_on f (by simp) (fun α r ↦ ?_)
    (fun _ _ hu hv ↦ by simp only [map_add, smul_add, hu, hv])
  simp only [map_smul, smul_comm _ r]; congr 1
  rw [skewPartial_basis, map_smul, skewPartial_basis, skewPartial_basis, map_smul,
    skewPartial_basis, smul_smul, smul_smul, smul_smul]
  have hij : i ≠ j := ne_of_gt hji
  by_cases hαi : α i = 0
  · simp [Function.update_of_ne hij, hαi]
  · by_cases hαj : α j = 0
    · simp [Function.update_of_ne hij.symm, hαj]
    · rw [Function.update_of_ne hij.symm, Function.update_of_ne hij, Function.update_comm hij]
      congr 1
      have hs : (∏ s ∈ Finset.univ.filter (· < j), q j s ^ Function.update α i (α i - 1) s) =
          ∏ s ∈ Finset.univ.filter (· < j), q j s ^ α s := Finset.prod_congr rfl fun _ hs ↦ by
        rw [Function.update_of_ne (ne_of_lt (lt_trans (Finset.mem_filter.mp hs).2 hji))]
      have hjmem : j ∈ Finset.univ.filter (· < i) := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji⟩
      have hr : q i j * (∏ r ∈ Finset.univ.filter (· < i),
          q i r ^ Function.update α j (α j - 1) r) =
          ∏ r ∈ Finset.univ.filter (· < i), q i r ^ α r := by
        rw [← Finset.mul_prod_erase _ _ hjmem,
          ← Finset.mul_prod_erase (Finset.univ.filter (· < i)) (fun r ↦ q i r ^ α r) hjmem,
          Function.update_self, ← mul_assoc, ← pow_succ',
          Nat.sub_add_cancel (Nat.pos_of_ne_zero hαj)]
        exact congrArg _ (Finset.prod_congr rfl fun _ hr ↦ by
          rw [Function.update_of_ne (Finset.mem_erase.mp hr).1])
      rw [hs, ← hr]; ring

/-- Exterior differential `d` on `TwistedExteriorAlgebra q`, mapping `mkForm q I f` to
`(-1) ^ I.card • ∑ i : Fin n, basisForm q I * mkForm q {i} (skewPartial q i f)`. -/
noncomputable def exteriorDiff (q : Matrix (Fin n) (Fin n) k) :
    TwistedExteriorAlgebra q →ₗ[k] TwistedExteriorAlgebra q where
  toFun ω := ∑ I : Finset (Fin n), (-1 : k) ^ I.card •
    ∑ i : Fin n, TwistedExteriorAlgebra.basisForm q I *
      TwistedExteriorAlgebra.mkForm q {i} (skewPartial q i (ω.coeffForm I))
  map_add' _ _ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [← smul_add, ← Finset.sum_add_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by
        rw [TwistedExteriorAlgebra.coeffForm_add, map_add, map_add, mul_add])
  map_smul' c _ := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [TwistedExteriorAlgebra.coeffForm_smul, map_smul, map_smul, mul_smul_comm, smul_comm c]

@[simp] theorem exteriorDiff_mkForm (q : Matrix (Fin n) (Fin n) k) (I : Finset (Fin n))
    (f : QuantumAffineSpace q) :
    exteriorDiff q (TwistedExteriorAlgebra.mkForm q I f) =
      (-1 : k) ^ I.card • ∑ i : Fin n, TwistedExteriorAlgebra.basisForm q I *
        TwistedExteriorAlgebra.mkForm q {i} (skewPartial q i f) := by
  dsimp only [exteriorDiff, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single I (fun _ _ hLI ↦ by simp [hLI]) (absurd (Finset.mem_univ I))]; simp

/-- Evaluation of `exteriorDiff q` on a degree-zero form `ιForm q f`. -/
theorem exteriorDiff_ιForm (q : Matrix (Fin n) (Fin n) k) (f : QuantumAffineSpace q) :
    exteriorDiff q (TwistedExteriorAlgebra.ιForm q f) =
      ∑ i : Fin n, TwistedExteriorAlgebra.mkForm q {i} (skewPartial q i f) := by
  rw [TwistedExteriorAlgebra.ιForm_apply, exteriorDiff_mkForm, Finset.card_empty, pow_zero,
    one_smul]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [basisForm_eq_mkForm, ← TwistedExteriorAlgebra.one_def, one_mul]

/-- Evaluation of `exteriorDiff q` on a degree-zero generator `ιForm q (gen j)`. -/
theorem exteriorDiff_ιForm_gen (q : Matrix (Fin n) (Fin n) k) (j : Fin n) :
    exteriorDiff q (TwistedExteriorAlgebra.ιForm q (QuantumAffineSpace.gen j)) =
      TwistedExteriorAlgebra.basisForm q {j} := by
  rw [exteriorDiff_ιForm, Finset.sum_eq_single j (fun _ _ hij ↦ by simp [hij])
    (absurd (Finset.mem_univ j))]
  simp [basisForm_eq_mkForm]

private lemma exteriorDiff_basisForm_mul (q : Matrix (Fin n) (Fin n) k) (I : Finset (Fin n))
    (η : TwistedExteriorAlgebra q) :
    exteriorDiff q (TwistedExteriorAlgebra.basisForm q I * η) =
      (-1 : k) ^ I.card • (TwistedExteriorAlgebra.basisForm q I * exteriorDiff q η) := by
  rw [TwistedExteriorAlgebra.eq_sum_mkForm η, Finset.mul_sum, map_sum, map_sum, Finset.mul_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [basisForm_eq_mkForm q I, TwistedExteriorAlgebra.mkForm_mul_mkForm,
    exteriorDiff_mkForm, mul_smul_comm, smul_smul, ← pow_add, Finset.mul_sum]
  by_cases hIK : Disjoint I K
  · simp only [hIK, ↓reduceIte, map_smul, exteriorDiff_mkForm, map_one, one_mul,
      Finset.card_union_of_disjoint hIK, smul_comm (wedgeSign q I K), Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, basisForm_eq_mkForm q K, TwistedExteriorAlgebra.mkForm_mul_mkForm I K,
      ite_eq_left_iff.mpr (fun hc ↦ absurd hIK hc), smul_mul_assoc, map_one, one_mul,
      basisForm_eq_mkForm q (I ∪ K)]
  · simp only [hIK, ↓reduceIte, map_zero]; symm
    refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ ?_)
    rw [← mul_assoc, basisForm_eq_mkForm q K, TwistedExteriorAlgebra.mkForm_mul_mkForm I K,
      ite_eq_right_iff.mpr (fun hc ↦ absurd hc hIK), zero_mul]

private lemma exteriorDiff_ιForm_mul_ιForm {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric) (f g : QuantumAffineSpace q) :
    exteriorDiff q (TwistedExteriorAlgebra.ιForm q f * TwistedExteriorAlgebra.ιForm q g) =
      exteriorDiff q (TwistedExteriorAlgebra.ιForm q f) * TwistedExteriorAlgebra.ιForm q g +
        TwistedExteriorAlgebra.ιForm q f * exteriorDiff q (TwistedExteriorAlgebra.ιForm q g) := by
  rw [← map_mul, exteriorDiff_ιForm, exteriorDiff_ιForm, exteriorDiff_ιForm,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [skewPartial_mul hq i f g, map_add]; congr 1
  · simp [TwistedExteriorAlgebra.ιForm_apply]
  · simp [TwistedExteriorAlgebra.ιForm_apply, scaleAut_apply]

private lemma exteriorDiff_ιForm_mul_basisForm {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric) (f : QuantumAffineSpace q) (J : Finset (Fin n)) :
    exteriorDiff q (TwistedExteriorAlgebra.ιForm q f * TwistedExteriorAlgebra.basisForm q J) =
      exteriorDiff q (TwistedExteriorAlgebra.ιForm q f) * TwistedExteriorAlgebra.basisForm q J := by
  refine QuantumAffineSpace.induction_on f (by simp) (fun α r ↦ ?_)
    (fun _ _ hu hv ↦ by simp only [map_add, add_mul] at hu hv ⊢; rw [hu, hv])
  simp only [map_smul, smul_mul_assoc]; congr 1
  rw [exteriorDiff_ιForm, TwistedExteriorAlgebra.ιForm_apply,
    TwistedExteriorAlgebra.mkForm_empty_mul_basisForm, exteriorDiff_mkForm, Finset.sum_mul,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hiJ : i ∈ J
  · have h1 : ¬Disjoint J {i} := Finset.not_disjoint_iff.mpr ⟨i, hiJ, Finset.mem_singleton_self i⟩
    simp [basisForm_eq_mkForm, TwistedExteriorAlgebra.mkForm_mul_mkForm, h1, hiJ]
  · have h1 : Disjoint J {i} := Finset.disjoint_singleton_right.mpr hiJ
    have h2 : Disjoint {i} J := Finset.disjoint_singleton_left.mpr hiJ
    rw [basisForm_eq_mkForm q J, TwistedExteriorAlgebra.mkForm_mul_mkForm J {i},
      ite_eq_left_iff.mpr (fun hc ↦ absurd h1 hc),
      TwistedExteriorAlgebra.mkForm_mul_mkForm {i} J,
      ite_eq_left_iff.mpr (fun hc ↦ absurd h2 hc),
      map_one, one_mul, mul_one, Finset.union_comm J {i}, scaleHom_basis q J α, map_smul,
      skewPartial_basis q i α, map_smul (scaleHom q J),
      scaleHom_basis q J (Function.update α i (α i - 1))]
    simp only [map_smul, smul_smul]
    by_cases hαi : α i = 0
    · simp [hαi]
    · congr 1
      have hJs : J = J.filter (· < i) ∪ J.filter (i < ·) := by
        ext j; simp only [Finset.mem_union, Finset.mem_filter]
        exact ⟨fun hj ↦ (Ne.lt_or_gt fun hEq : j = i ↦ hiJ (hEq ▸ hj)).imp
            (fun h ↦ ⟨hj, h⟩) (fun h ↦ ⟨hj, h⟩),
          fun h ↦ h.elim And.left And.left⟩
      have hJd : Disjoint (J.filter (· < i)) (J.filter (i < ·)) :=
        Finset.disjoint_filter.mpr fun _ _ a b ↦ lt_asymm a b
      have hcard : J.card = (J.filter (· < i)).card + (J.filter (i < ·)).card := by
        conv_lhs => rw [hJs, Finset.card_union_of_disjoint hJd]
      have hws1 : wedgeSign q J {i} =
          (-1 : k) ^ (J.filter (i < ·)).card * ∏ j ∈ J.filter (i < ·), q i j := by
        rw [wedgeSign_def, Finset.prod_congr rfl (g := fun j ↦ if i < j then -q i j else 1)
            fun j _ ↦ by by_cases hij : i < j <;> simp [Finset.filter_singleton, hij],
          Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_neg]
      have hws2 : wedgeSign q {i} J =
          (-1 : k) ^ (J.filter (· < i)).card * ∏ j ∈ J.filter (· < i), q j i := by
        rw [wedgeSign_def, Finset.prod_singleton, Finset.prod_neg]
      have hSs : (∏ r : Fin n, (∏ j ∈ J, q j r) ^ α r) = (∏ j ∈ J, q j i) *
            ∏ r : Fin n, (∏ j ∈ J, q j r) ^ Function.update α i (α i - 1) r := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ
            (fun r ↦ (∏ j ∈ J, q j r) ^ Function.update α i (α i - 1) r) (Finset.mem_univ i),
          Function.update_self, ← mul_assoc, ← pow_succ',
          Nat.sub_add_cancel (Nat.pos_of_ne_zero hαi)]
        exact congrArg _ (Finset.prod_congr rfl fun _ hr ↦ by
          rw [Function.update_of_ne (Finset.mem_erase.mp hr).1])
      have hqc : (∏ j ∈ J.filter (i < ·), q i j) * (∏ j ∈ J, q j i) =
          ∏ j ∈ J.filter (· < i), q j i := by
        have hqp : (∏ j ∈ J, q j i) = (∏ j ∈ J.filter (· < i), q j i) *
            ∏ j ∈ J.filter (i < ·), q j i := by conv_lhs => rw [hJs]; exact Finset.prod_union hJd
        rw [hqp, mul_comm (∏ j ∈ J.filter (· < i), q j i), ← mul_assoc,
          ← Finset.prod_mul_distrib, Finset.prod_eq_one fun j _ ↦ hq.mul_swap i j, one_mul]
      have hsg : (-1 : k) ^ J.card * (-1 : k) ^ (J.filter (i < ·)).card =
          (-1 : k) ^ (J.filter (· < i)).card := by
        rw [hcard, pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp
      rw [hws1, hws2, hSs]
      calc _ = ((-1 : k) ^ J.card * (-1 : k) ^ (J.filter (i < ·)).card) *
              ((∏ j ∈ J.filter (i < ·), q i j) * (∏ j ∈ J, q j i)) *
              ((α i : k) * (∏ r ∈ Finset.univ.filter (· < i), q i r ^ α r) *
                (∏ r : Fin n, (∏ j ∈ J, q j r) ^ Function.update α i (α i - 1) r)) := by ring
        _ = _ := by rw [hsg, hqc]

private lemma exteriorDiff_d_ιForm_eq_zero {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric) (f : QuantumAffineSpace q) :
    exteriorDiff q (exteriorDiff q (TwistedExteriorAlgebra.ιForm q f)) = 0 := by
  rw [exteriorDiff_ιForm, map_sum]
  simp_rw [exteriorDiff_mkForm, Finset.card_singleton, pow_one, neg_one_smul]
  rw [Finset.sum_neg_distrib, neg_eq_zero, Finset.sum_comm]
  have hterm : ∀ i j : Fin n,
      TwistedExteriorAlgebra.basisForm q {i} *
        TwistedExteriorAlgebra.mkForm q {j} (skewPartial q j (skewPartial q i f)) =
      if i < j then TwistedExteriorAlgebra.mkForm q {i, j} (skewPartial q j (skewPartial q i f))
      else if j < i then
        -TwistedExteriorAlgebra.mkForm q {j, i} (skewPartial q i (skewPartial q j f))
      else 0 := fun i j ↦ by
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hdisj : Disjoint ({i} : Finset (Fin n)) {j} :=
        Finset.disjoint_singleton.mpr (ne_of_lt hij)
      have hws : wedgeSign q {i} {j} = 1 := by
        rw [wedgeSign_def, Finset.prod_singleton]
        exact Finset.prod_eq_one fun x hx ↦ absurd (Finset.mem_filter.mp hx).2
          (not_lt_of_gt <| (Finset.mem_singleton.mp (Finset.mem_filter.mp hx).1) ▸ hij)
      simp only [hij, ↓reduceIte, basisForm_eq_mkForm,
        TwistedExteriorAlgebra.mkForm_mul_mkForm, hdisj, hws, one_smul, map_one, one_mul]; rfl
    · simp [basisForm_eq_mkForm]
    · have hdisj : Disjoint ({i} : Finset (Fin n)) {j} :=
        Finset.disjoint_singleton.mpr (ne_of_gt hji)
      have hws : wedgeSign q {i} {j} = -q j i := by
        rw [wedgeSign_def, Finset.prod_singleton,
          show ({j} : Finset (Fin n)).filter (· < i) = {j} by
            ext x; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
            rintro rfl; exact hji, Finset.prod_singleton]
      have hun : ({i} : Finset (Fin n)) ∪ {j} = {j, i} := by ext x; simp [or_comm]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt_of_gt hji)),
        ite_eq_left_iff.mpr (fun h ↦ absurd hji h), basisForm_eq_mkForm q {i},
        TwistedExteriorAlgebra.mkForm_mul_mkForm, ite_eq_left_iff.mpr (fun h ↦ absurd hdisj h),
        hws, hun, map_one, one_mul, skewPartial_comm_of_lt q hji f, map_smul, smul_smul,
        neg_mul, hq.mul_swap j i, neg_one_smul]
  simp_rw [hterm]
  have hsplit : ∀ j i : Fin n,
      (if i < j then TwistedExteriorAlgebra.mkForm q {i, j} (skewPartial q j (skewPartial q i f))
      else if j < i then
        -TwistedExteriorAlgebra.mkForm q {j, i} (skewPartial q i (skewPartial q j f)) else 0) =
      (if i < j then
        TwistedExteriorAlgebra.mkForm q {i, j} (skewPartial q j (skewPartial q i f)) else 0) +
      (if j < i then
        -TwistedExteriorAlgebra.mkForm q {j, i} (skewPartial q i (skewPartial q j f)) else 0) :=
    fun j i ↦ by
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h, not_lt_of_gt h]
      · simp
      · simp [h, not_lt_of_gt h]
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun j i ↦ if j < i then
      -TwistedExteriorAlgebra.mkForm q {j, i} (skewPartial q i (skewPartial q j f)) else 0),
    ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun _ _ ↦ by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun _ _ ↦ by split_ifs <;> simp

/-- `(TwistedExteriorAlgebra q, exteriorGrade q, exteriorDiff q)` is a differential graded algebra
whenever `q` is multiplicatively antisymmetric, under standard Lean axioms. -/
theorem isDifferentialGradedAlgebra_exteriorDiff {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric) :
    IsDifferentialGradedAlgebra (exteriorGrade q) (exteriorDiff q) where
  map_mem {m ω} hω := by
    rw [TwistedExteriorAlgebra.eq_sum_mkForm ω, map_sum]
    refine Submodule.sum_mem _ fun I _ ↦ ?_
    by_cases hI : I.card = m
    · subst hI; rw [exteriorDiff_mkForm]
      exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦
        SetLike.mul_mem_graded (basisForm_mem_exteriorGrade I)
          (by simpa using mkForm_mem_exteriorGrade {i} (skewPartial q i (ω.coeffForm I))))
    · rw [(mem_exteriorGrade_iff m ω).mp hω I hI, map_zero, map_zero]; exact zero_mem _
  d_comp_d := LinearMap.ext fun ω ↦ by
    change exteriorDiff q (exteriorDiff q ω) = 0
    rw [TwistedExteriorAlgebra.eq_sum_mkForm ω, map_sum, map_sum]
    exact Finset.sum_eq_zero fun I _ ↦ by
      rw [← TwistedExteriorAlgebra.basisForm_mul_mkForm_empty,
        ← TwistedExteriorAlgebra.ιForm_apply, exteriorDiff_basisForm_mul, map_smul,
        exteriorDiff_basisForm_mul, exteriorDiff_d_ιForm_eq_zero hq, mul_zero, smul_zero,
        smul_zero]
  leibniz {m ω} hω η := by
    have h0 : ∀ (f : QuantumAffineSpace q) (ζ : TwistedExteriorAlgebra q),
        exteriorDiff q (TwistedExteriorAlgebra.ιForm q f * ζ) =
          exteriorDiff q (TwistedExteriorAlgebra.ιForm q f) * ζ +
            TwistedExteriorAlgebra.ιForm q f * exteriorDiff q ζ := fun f ζ ↦ by
      rw [TwistedExteriorAlgebra.eq_sum_mkForm ζ, Finset.mul_sum, map_sum, Finset.mul_sum,
        map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      set g := ζ.coeffForm J
      have hcomm : TwistedExteriorAlgebra.ιForm q f * TwistedExteriorAlgebra.basisForm q J =
          TwistedExteriorAlgebra.basisForm q J *
            TwistedExteriorAlgebra.ιForm q (scaleHom q J f) := by
        rw [TwistedExteriorAlgebra.ιForm_apply, TwistedExteriorAlgebra.ιForm_apply,
          TwistedExteriorAlgebra.mkForm_empty_mul_basisForm,
          TwistedExteriorAlgebra.basisForm_mul_mkForm_empty]
      rw [← TwistedExteriorAlgebra.basisForm_mul_mkForm_empty J g,
        ← TwistedExteriorAlgebra.ιForm_apply g, ← mul_assoc, hcomm, mul_assoc,
        exteriorDiff_basisForm_mul, exteriorDiff_ιForm_mul_ιForm hq, mul_add, smul_add,
        ← mul_assoc, ← smul_mul_assoc, ← exteriorDiff_basisForm_mul, ← hcomm,
        exteriorDiff_ιForm_mul_basisForm hq, mul_assoc,
        ← mul_assoc (TwistedExteriorAlgebra.basisForm q J), ← hcomm,
        mul_assoc (TwistedExteriorAlgebra.ιForm q f), ← mul_smul_comm,
        ← exteriorDiff_basisForm_mul]
    rw [TwistedExteriorAlgebra.eq_sum_mkForm ω, Finset.sum_mul, map_sum, map_sum,
      Finset.sum_mul, Finset.sum_mul, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    by_cases hI : I.card = m
    · subst hI; set f := ω.coeffForm I
      rw [← TwistedExteriorAlgebra.basisForm_mul_mkForm_empty I f,
        ← TwistedExteriorAlgebra.ιForm_apply f, mul_assoc, exteriorDiff_basisForm_mul, h0 f η,
        mul_add, smul_add, ← mul_assoc, ← smul_mul_assoc, ← exteriorDiff_basisForm_mul,
        ← mul_assoc]
    · rw [(mem_exteriorGrade_iff m ω).mp hω I hI, map_zero, zero_mul, map_zero, zero_mul, zero_mul,
        smul_zero, add_zero]

/-- Exact identification of the image of `TwistedExteriorAlgebra.ιForm q` with
`exteriorGrade q 0`. -/
theorem range_ιForm_eq_exteriorGrade_zero (q : Matrix (Fin n) (Fin n) k) :
    LinearMap.range (TwistedExteriorAlgebra.ιForm q).toLinearMap = exteriorGrade q 0 := by
  ext ω
  refine ⟨by
      rintro ⟨f, rfl⟩
      change TwistedExteriorAlgebra.ιForm q f ∈ exteriorGrade q 0
      rw [TwistedExteriorAlgebra.ιForm_apply, ← Finset.card_empty (α := Fin n)]
      exact mkForm_mem_exteriorGrade ∅ f,
    fun hω ↦ ?_⟩
  refine ⟨ω.coeffForm ∅, TwistedExteriorAlgebra.ext (funext fun I ↦ ?_)⟩
  by_cases hI : I = ∅
  · subst hI; simp
  · simp [hI, (mem_exteriorGrade_iff 0 ω).mp hω I
      (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hI))]

private lemma prod_map_basisForm_singleton (q : Matrix (Fin n) (Fin n) k) :
    ∀ l : List (Fin n), l.Pairwise (· < ·) →
      (l.map fun i ↦ TwistedExteriorAlgebra.basisForm q {i}).prod =
        TwistedExteriorAlgebra.basisForm q l.toFinset
  | [], _ => by simp [basisForm_eq_mkForm, TwistedExteriorAlgebra.one_def]
  | a :: t, hl => by
    rw [List.pairwise_cons] at hl
    rw [List.map_cons, List.prod_cons, prod_map_basisForm_singleton q t hl.2,
      TwistedExteriorAlgebra.basisForm_mul_basisForm]
    have hdisj : Disjoint ({a} : Finset (Fin n)) t.toFinset :=
      Finset.disjoint_singleton_left.mpr fun hm ↦ lt_irrefl a (hl.1 a (List.mem_toFinset.mp hm))
    have hws : wedgeSign q {a} t.toFinset = 1 := by
      rw [wedgeSign_def, Finset.prod_singleton]
      exact Finset.prod_eq_one fun b hb ↦ absurd (Finset.mem_filter.mp hb).2
        (not_lt_of_gt (hl.1 b (List.mem_toFinset.mp (Finset.mem_filter.mp hb).1)))
    simp only [hdisj, ↓reduceIte, hws, one_smul, List.toFinset_cons]; rfl

/-- Left-density identity `exteriorGrade q m = leftDiffSpan (exteriorDiff q) (ιForm q) m` for
multiplicatively antisymmetric `q`. -/
theorem exteriorGrade_eq_leftDiffSpan {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric) (m : ℕ) :
    exteriorGrade q m = leftDiffSpan (exteriorDiff q) (TwistedExteriorAlgebra.ιForm q) m := by
  have hdga := isDifferentialGradedAlgebra_exteriorDiff hq
  rw [leftDiffSpan_def]
  refine le_antisymm ?_ ?_
  · intro ω hω
    rw [TwistedExteriorAlgebra.eq_sum_mkForm ω]
    refine Submodule.sum_mem _ fun I _ ↦ ?_
    by_cases hI : I.card = m
    · subst hI
      let l : List (Fin n) := I.sort (· ≤ ·)
      have hl_len : l.length = I.card := Finset.length_sort (· ≤ ·)
      have hlist : (List.ofFn fun r : Fin I.card ↦
          exteriorDiff q (TwistedExteriorAlgebra.ιForm q
            (QuantumAffineSpace.gen (l.get (r.cast hl_len.symm))))) =
          l.map (fun i ↦ TwistedExteriorAlgebra.basisForm q {i}) := by
        apply List.ext_getElem
        · simp [hl_len]
        · intro r hr _; simp only [List.getElem_ofFn, List.getElem_map, exteriorDiff_ιForm_gen]; rfl
      have hprod : (List.ofFn fun r : Fin I.card ↦
          exteriorDiff q (TwistedExteriorAlgebra.ιForm q
            (QuantumAffineSpace.gen (l.get (r.cast hl_len.symm))))).prod =
          TwistedExteriorAlgebra.basisForm q I := by
        rw [hlist, prod_map_basisForm_singleton q l (I.sortedLT_sort).pairwise]
        congr 1; ext x; simp [l]
      let a₀ : QuantumAffineSpace q := (scaleAut q hq I).symm (ω.coeffForm I)
      have heq : TwistedExteriorAlgebra.mkForm q I (ω.coeffForm I) =
          TwistedExteriorAlgebra.ιForm q a₀ *
            (List.ofFn fun r : Fin I.card ↦ exteriorDiff q (TwistedExteriorAlgebra.ιForm q
              (QuantumAffineSpace.gen (l.get (r.cast hl_len.symm))))).prod := by
        rw [hprod, TwistedExteriorAlgebra.ιForm_apply,
          TwistedExteriorAlgebra.mkForm_empty_mul_basisForm, ← scaleAut_apply q hq I a₀]
        simp [a₀]
      exact Submodule.subset_span
        ⟨a₀, fun r ↦ QuantumAffineSpace.gen (l.get (r.cast hl_len.symm)), heq⟩
    · rw [(mem_exteriorGrade_iff m ω).mp hω I hI, map_zero]; exact zero_mem _
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨a₀, as, rfl⟩
    have hmem0 : ∀ g : QuantumAffineSpace q,
        TwistedExteriorAlgebra.ιForm q g ∈ exteriorGrade q 0 := fun g ↦ by
      rw [TwistedExteriorAlgebra.ιForm_apply, ← Finset.card_empty (α := Fin n)]
      exact mkForm_mem_exteriorGrade ∅ g
    have hprod_mem : ∀ (r : ℕ) (bs : Fin r → QuantumAffineSpace q),
        (List.ofFn fun j : Fin r ↦
          exteriorDiff q (TwistedExteriorAlgebra.ιForm q (bs j))).prod ∈ exteriorGrade q r := by
      intro r; induction r with
      | zero => intro _; simpa using SetLike.one_mem_graded (exteriorGrade q)
      | succ r ih =>
        intro bs; rw [List.ofFn_succ, List.prod_cons]
        have hm := SetLike.mul_mem_graded (hdga.map_mem (hmem0 (bs 0))) (ih fun j ↦ bs j.succ)
        rwa [add_comm 1 r] at hm
    have hm := SetLike.mul_mem_graded (hmem0 a₀) (hprod_mem m as)
    rwa [Nat.zero_add] at hm

end SkewPartialsAndDiff

section TwistedExteriorCalculus

/-- The canonical `n`-dimensional twisted exterior differential calculus on `QuantumAffineSpace q`
associated to a multiplicatively antisymmetric parameter matrix `q`, constructed under standard
Lean axioms. -/
@[expose] noncomputable def twistedExteriorCalculus {k : Type*} [CommRing k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) k) (hq : q.IsMultAntisymmetric) :
    DifferentialCalculus k (QuantumAffineSpace q) where
  Ω := TwistedExteriorAlgebra q
  𝒜 := exteriorGrade q
  d := exteriorDiff q
  isDGA := isDifferentialGradedAlgebra_exteriorDiff hq
  ι := TwistedExteriorAlgebra.ιForm q
  ι_injective := TwistedExteriorAlgebra.ιForm_injective
  range_ι := range_ιForm_eq_exteriorGrade_zero q
  density := exteriorGrade_eq_leftDiffSpan hq

@[simp] theorem twistedExteriorCalculus_ι_apply {k : Type*} [CommRing k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) k) (hq : q.IsMultAntisymmetric) (a : QuantumAffineSpace q) :
    (twistedExteriorCalculus q hq).ι a = TwistedExteriorAlgebra.mkForm q ∅ a :=
  TwistedExteriorAlgebra.ιForm_apply a

private def formVal {k : Type*} [CommRing k] {n m : ℕ}
    {q : Matrix (Fin n) (Fin n) k} {hq : q.IsMultAntisymmetric}
    (ω : (twistedExteriorCalculus q hq).Forms m) : TwistedExteriorAlgebra q :=
  ω.val

private lemma formVal_ext {k : Type*} [CommRing k] {n m : ℕ}
    {q : Matrix (Fin n) (Fin n) k} {hq : q.IsMultAntisymmetric}
    {ω η : (twistedExteriorCalculus q hq).Forms m} (h : formVal ω = formVal η) : ω = η :=
  DifferentialCalculus.Forms.ext h

private lemma formVal_coeffForm {k : Type*} [CommRing k] {n m : ℕ}
    {q : Matrix (Fin n) (Fin n) k} {hq : q.IsMultAntisymmetric}
    (ω : (twistedExteriorCalculus q hq).Forms m) (I : Finset (Fin n)) :
    (formVal ω).coeffForm I = ω.val.coeffForm I := rfl

private lemma algebraZero_eq_zero {k : Type*} [CommRing k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) k) (hq : q.IsMultAntisymmetric) :
    @id (TwistedExteriorAlgebra q) (0 : (twistedExteriorCalculus q hq).Ω) = 0 := by
  have h0 : @id (TwistedExteriorAlgebra q) (0 : (twistedExteriorCalculus q hq).Ω) =
      TwistedExteriorAlgebra.mkForm q ∅ 0 := by
    change (0 : (twistedExteriorCalculus q hq).Ω) = _
    rw [← map_zero (twistedExteriorCalculus q hq).ι, twistedExteriorCalculus_ι_apply]
  rw [h0]
  exact TwistedExteriorAlgebra.ext <| funext fun _ ↦ by simp

private lemma formVal_zero {k : Type*} [CommRing k] {n m : ℕ}
    (q : Matrix (Fin n) (Fin n) k) (hq : q.IsMultAntisymmetric) :
    formVal (0 : (twistedExteriorCalculus q hq).Forms m) = 0 :=
  algebraZero_eq_zero q hq

private lemma formVal_add {k : Type*} [CommRing k] {n m : ℕ}
    {q : Matrix (Fin n) (Fin n) k} {hq : q.IsMultAntisymmetric}
    (ω η : (twistedExteriorCalculus q hq).Forms m) :
    formVal (ω + η) = formVal ω + formVal η := by
  have hsum : formVal (ω + η) =
      ∑ I : Finset (Fin n), TwistedExteriorAlgebra.mkForm q I
        ((formVal ω).coeffForm I + (formVal η).coeffForm I) := by
    change (ω + η).val = _
    rw [DifferentialCalculus.Forms.add_val]
    change formVal ω + formVal η = _
    conv_lhs =>
      rw [TwistedExteriorAlgebra.eq_sum_mkForm (formVal ω),
        TwistedExteriorAlgebra.eq_sum_mkForm (formVal η), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun I _ ↦ (map_add (TwistedExteriorAlgebra.mkForm q I) _ _).symm
  rw [hsum]
  exact TwistedExteriorAlgebra.ext <| funext fun I ↦ by
    simp [TwistedExteriorAlgebra.coeffForm_sum, Finset.sum_add_distrib]

private lemma formVal_smul_base {k : Type*} [CommRing k] {n m : ℕ}
    {q : Matrix (Fin n) (Fin n) k} {hq : q.IsMultAntisymmetric}
    (c : k) (ω : (twistedExteriorCalculus q hq).Forms m) :
    formVal (c • ω) = c • formVal ω := by
  have hsum : formVal (c • ω) =
      ∑ I : Finset (Fin n), TwistedExteriorAlgebra.mkForm q I (c • (formVal ω).coeffForm I) := by
    change (c • ω).val = _
    rw [DifferentialCalculus.Forms.smul_base_val]
    change c • formVal ω = _
    conv_lhs => rw [TwistedExteriorAlgebra.eq_sum_mkForm (formVal ω), Finset.smul_sum]
    exact Finset.sum_congr rfl fun I _ ↦ (map_smul (TwistedExteriorAlgebra.mkForm q I) c _).symm
  rw [hsum]
  exact TwistedExteriorAlgebra.ext <| funext fun I ↦ by
    simp [TwistedExteriorAlgebra.coeffForm_sum]

private lemma formVal_neg {k : Type*} [CommRing k] {n m : ℕ}
    {q : Matrix (Fin n) (Fin n) k} {hq : q.IsMultAntisymmetric}
    (ω : (twistedExteriorCalculus q hq).Forms m) :
    formVal (-ω) = -formVal ω := by
  rw [show -ω = (-1 : k) • ω from (neg_one_smul k ω).symm, formVal_smul_base]
  exact TwistedExteriorAlgebra.ext <| funext fun _ ↦ by simp

private lemma formVal_smul_left {k : Type*} [CommRing k] {n m : ℕ}
    {q : Matrix (Fin n) (Fin n) k} {hq : q.IsMultAntisymmetric}
    (a : QuantumAffineSpace q) (ω : (twistedExteriorCalculus q hq).Forms m) :
    formVal (a • ω) = TwistedExteriorAlgebra.mkForm q ∅ a * formVal ω := by
  change (a • ω).val = _
  rw [DifferentialCalculus.Forms.smul_left_val, twistedExteriorCalculus_ι_apply]
  rfl

private lemma formVal_smul_right {k : Type*} [CommRing k] {n m : ℕ}
    {q : Matrix (Fin n) (Fin n) k} {hq : q.IsMultAntisymmetric}
    (a : QuantumAffineSpace q) (ω : (twistedExteriorCalculus q hq).Forms m) :
    formVal (op a • ω) = formVal ω * TwistedExteriorAlgebra.mkForm q ∅ a := by
  change (op a • ω).val = _
  rw [DifferentialCalculus.Forms.smul_right_val, twistedExteriorCalculus_ι_apply]
  rfl

private lemma formVal_wedge {k : Type*} [CommRing k] {n m₁ m₂ : ℕ}
    {q : Matrix (Fin n) (Fin n) k} {hq : q.IsMultAntisymmetric}
    (ω : (twistedExteriorCalculus q hq).Forms m₁)
    (η : (twistedExteriorCalculus q hq).Forms m₂) :
    formVal ((twistedExteriorCalculus q hq).wedge ω η) = formVal ω * formVal η :=
  (twistedExteriorCalculus q hq).wedge_val ω η

private lemma formVal_formsCast {k : Type*} [CommRing k] {n m₁ m₂ : ℕ}
    {q : Matrix (Fin n) (Fin n) k} {hq : q.IsMultAntisymmetric}
    (h : m₁ = m₂) (ω : (twistedExteriorCalculus q hq).Forms m₁) :
    formVal ((twistedExteriorCalculus q hq).formsCast h ω) = formVal ω :=
  (twistedExteriorCalculus q hq).formsCast_val h ω

private lemma coeffForm_formVal_sum {k : Type*} [CommRing k] {n m : ℕ}
    {q : Matrix (Fin n) (Fin n) k} {hq : q.IsMultAntisymmetric} {ι : Type*}
    (s : Finset ι) (f : ι → (twistedExteriorCalculus q hq).Forms m) (L : Finset (Fin n)) :
    (formVal (∑ i ∈ s, f i)).coeffForm L = ∑ i ∈ s, (formVal (f i)).coeffForm L := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, formVal_zero, TwistedExteriorAlgebra.coeffForm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, formVal_add, TwistedExteriorAlgebra.coeffForm_add, ih,
      Finset.sum_insert ha]

/-- Top-degree volume form `dx_0 ∧ ⋯ ∧ dx_{n-1}` in `(twistedExteriorCalculus q hq).Forms n`. -/
noncomputable def topVolumeForm {k : Type*} [CommRing k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) k) (hq : q.IsMultAntisymmetric) :
    (twistedExteriorCalculus q hq).Forms n :=
  ⟨TwistedExteriorAlgebra.basisForm q Finset.univ, by
    change TwistedExteriorAlgebra.basisForm q Finset.univ ∈ exteriorGrade q n
    rw [mem_exteriorGrade_iff]
    intro I hI
    simp [show I ≠ Finset.univ from fun h ↦ hI (h ▸ by simp)]⟩

@[simp] theorem topVolumeForm_val {k : Type*} [CommRing k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) k) (hq : q.IsMultAntisymmetric) :
    (topVolumeForm q hq).val = TwistedExteriorAlgebra.basisForm q Finset.univ := by rfl

private lemma formVal_topVolumeForm {k : Type*} [CommRing k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) k) (hq : q.IsMultAntisymmetric) :
    formVal (topVolumeForm q hq) = TwistedExteriorAlgebra.basisForm q Finset.univ := rfl

/-- Over any nontrivial commutative ring `k`, `twistedExteriorCalculus q hq` has dimension `n`
under standard Lean axioms. -/
theorem hasDimension_twistedExteriorCalculus {k : Type*} [CommRing k] [Nontrivial k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) k) (hq : q.IsMultAntisymmetric) :
    (twistedExteriorCalculus q hq).HasDimension n := by
  rw [DifferentialCalculus.hasDimension_iff]
  refine ⟨⟨⟨topVolumeForm q hq, 0, fun h ↦ ?_⟩⟩, fun m hnm ↦ ⟨fun ω η ↦ ?_⟩⟩
  · have hc := congrArg (fun x : (twistedExteriorCalculus q hq).Forms n ↦
      (formVal x).coeffForm Finset.univ) h
    simp only [formVal_topVolumeForm, formVal_zero, TwistedExteriorAlgebra.coeffForm_basisForm,
      ↓reduceIte, TwistedExteriorAlgebra.coeffForm_zero] at hc
    exact one_ne_zero hc
  · have hzero : ∀ ζ : (twistedExteriorCalculus q hq).Forms m, ζ = 0 := fun ζ ↦
      formVal_ext <| by
        rw [formVal_zero]
        exact TwistedExteriorAlgebra.ext <| funext fun I ↦
          (mem_exteriorGrade_iff m ζ.val).mp ζ.mem I
            (by have := I.card_le_univ.trans_eq (Fintype.card_fin n); omega)
    rw [hzero ω, hzero η]

private lemma coeff_skewPartial_apply {k : Type*} [CommRing k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) k) (i : Fin n) (f : QuantumAffineSpace q)
    (α : Fin n → ℕ) (hα : 1 ≤ α i) :
    QuantumAffineSpace.coeff (Function.update α i (α i - 1)) (skewPartial q i f) =
      QuantumAffineSpace.coeff α f *
        ((α i : k) * ∏ r ∈ Finset.univ.filter (· < i), q i r ^ α r) := by
  refine QuantumAffineSpace.induction_on f (by simp) (fun γ c ↦ ?_)
    (fun _ _ hu hv ↦ by rw [map_add, map_add, map_add, hu, hv, add_mul])
  rw [map_smul, skewPartial_basis, map_smul, map_smul, map_smul,
    QuantumAffineSpace.coeff_basis, QuantumAffineSpace.coeff_basis]
  simp only [smul_eq_mul]
  by_cases hγi : γ i = 0
  · simp [hγi, show γ ≠ α from fun h ↦ by subst h; omega]
  · have hiff : Function.update γ i (γ i - 1) = Function.update α i (α i - 1) ↔ γ = α := by
      refine ⟨fun h ↦ funext fun r ↦ ?_, fun h ↦ h ▸ rfl⟩
      by_cases hri : r = i
      · subst hri; have hi := congrFun h r; simp only [Function.update_self] at hi; omega
      · simpa [hri] using congrFun h r
    by_cases hEq : γ = α
    · subst hEq; simp
    · simp [hiff, hEq]

/-- Over a field of characteristic zero, `twistedExteriorCalculus q hq` is connected under standard
Lean axioms. -/
theorem isConnected_twistedExteriorCalculus {k : Type*} [Field k] [CharZero k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) k) (hq : q.IsMultAntisymmetric) :
    (twistedExteriorCalculus q hq).IsConnected := by
  refine (twistedExteriorCalculus q hq).isConnected_of_imp fun f hf ↦ ?_
  have hf' : exteriorDiff q (TwistedExteriorAlgebra.ιForm q f) = 0 := by
    exact (congrArg (@id (TwistedExteriorAlgebra q)) hf).trans (algebraZero_eq_zero q hq)
  rw [exteriorDiff_ιForm] at hf'
  have hpart : ∀ i : Fin n, skewPartial q i f = 0 := fun i ↦ by
    have hi := congrArg (fun ω : TwistedExteriorAlgebra q ↦ ω.coeffForm {i}) hf'
    rw [TwistedExteriorAlgebra.coeffForm_zero, TwistedExteriorAlgebra.coeffForm_sum,
      Finset.sum_eq_single i (fun _ _ hji ↦ by simp [Finset.singleton_inj, Ne.symm hji])
        (absurd (Finset.mem_univ i))] at hi
    simpa using hi
  refine ⟨QuantumAffineSpace.coeff 0 f, ?_⟩
  ext α; rw [QuantumAffineSpace.coeff_algebraMap]
  by_cases hα0 : α = 0
  · subst hα0; simp
  · simp only [hα0, ↓reduceIte]
    have ⟨i, hi⟩ : ∃ i : Fin n, α i ≠ 0 := by
      by_contra hall; push Not at hall; exact hα0 (funext hall)
    have hcoeff := coeff_skewPartial_apply q i f α (Nat.pos_of_ne_zero hi)
    rw [hpart i, map_zero] at hcoeff
    have hprod_ne : (∏ r ∈ Finset.univ.filter (· < i), q i r ^ α r) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r _ ↦ pow_ne_zero _ (hq.ne_zero i r)
    exact ((mul_eq_zero.mp hcoeff.symm).resolve_right (mul_ne_zero (Nat.cast_ne_zero.mpr hi)
      hprod_ne)).symm

/-- `topVolumeForm q hq` is a volume form of `twistedExteriorCalculus q hq` under standard Lean
axioms. -/
theorem isVolumeForm_topVolumeForm {k : Type*} [CommRing k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) k) (hq : q.IsMultAntisymmetric) :
    (twistedExteriorCalculus q hq).IsVolumeForm (topVolumeForm q hq) := by
  rw [DifferentialCalculus.isVolumeForm_iff]
  have hrv : ∀ a : QuantumAffineSpace q,
      formVal (op a • topVolumeForm q hq) = TwistedExteriorAlgebra.mkForm q Finset.univ a :=
    fun a ↦ by
      rw [formVal_smul_right, formVal_topVolumeForm,
        TwistedExteriorAlgebra.basisForm_mul_mkForm_empty]
  have hright : Function.Bijective (fun a : QuantumAffineSpace q ↦ op a • topVolumeForm q hq) := by
    refine ⟨fun a b hab ↦ ?_, fun η ↦ ⟨η.val.coeffForm Finset.univ, ?_⟩⟩
    · have hc := congrArg (fun x : (twistedExteriorCalculus q hq).Forms n ↦
        (formVal x).coeffForm Finset.univ) hab
      simpa [hrv] using hc
    · refine formVal_ext <| TwistedExteriorAlgebra.ext <| funext fun I ↦ ?_
      rw [hrv, TwistedExteriorAlgebra.coeffForm_mkForm, formVal_coeffForm]
      by_cases hI : I = Finset.univ
      · subst hI; simp
      · simp only [hI, ↓reduceIte]
        exact ((mem_exteriorGrade_iff n η.val).mp η.mem I (ne_of_lt ((Finset.card_lt_card
          (Finset.ssubset_univ_iff.mpr hI)).trans_eq (Fintype.card_fin n)))).symm
  have hleft : (fun a : QuantumAffineSpace q ↦ a • topVolumeForm q hq) =
      (fun a ↦ op a • topVolumeForm q hq) ∘ scaleAut q hq Finset.univ := funext fun a ↦
    formVal_ext <| by
      rw [Function.comp_apply, hrv, formVal_smul_left, formVal_topVolumeForm, scaleAut_apply,
        TwistedExteriorAlgebra.mkForm_empty_mul_basisForm]
  exact ⟨hright, hleft ▸ hright.comp (scaleAut q hq Finset.univ).bijective⟩

/-- Evaluation of the right volume projection `π_ω` of `topVolumeForm q hq` on an `n`-form `η`
recovers its top Grassmann coordinate `η.val.coeffForm Finset.univ`. -/
@[simp] theorem volumeRightProj_topVolumeForm_apply {k : Type*} [CommRing k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) k) (hq : q.IsMultAntisymmetric)
    (η : (twistedExteriorCalculus q hq).Forms n) :
    (twistedExteriorCalculus q hq).volumeRightProj (isVolumeForm_topVolumeForm q hq) η =
      η.val.coeffForm Finset.univ := by
  have hvol := (twistedExteriorCalculus q hq).isVolumeForm_iff.mp (isVolumeForm_topVolumeForm q hq)
  refine hvol.1.1 ?_
  dsimp only
  rw [(twistedExteriorCalculus q hq).op_volumeRightProj_smul]
  refine formVal_ext <| TwistedExteriorAlgebra.ext <| funext fun I ↦ ?_
  rw [formVal_smul_right, formVal_topVolumeForm, TwistedExteriorAlgebra.basisForm_mul_mkForm_empty,
    TwistedExteriorAlgebra.coeffForm_mkForm, formVal_coeffForm]
  by_cases hI : I = Finset.univ
  · subst hI; simp
  · simp only [hI, ↓reduceIte]
    exact (mem_exteriorGrade_iff n η.val).mp η.mem I (ne_of_lt ((Finset.card_lt_card
      (Finset.ssubset_univ_iff.mpr hI)).trans_eq (Fintype.card_fin n)))

/-- The Nakayama volume automorphism associated to `topVolumeForm q hq` coincides with
`scaleAut q hq Finset.univ` under standard Lean axioms. -/
theorem volumeAut_topVolumeForm {k : Type*} [CommRing k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) k) (hq : q.IsMultAntisymmetric) :
    (twistedExteriorCalculus q hq).volumeAut (isVolumeForm_topVolumeForm q hq) =
      scaleAut q hq Finset.univ := by
  refine AlgEquiv.ext fun a ↦ (twistedExteriorCalculus q hq).volumeAut_eq_of_smul_eq
    (isVolumeForm_topVolumeForm q hq) (formVal_ext ?_)
  rw [formVal_smul_left, formVal_smul_right, formVal_topVolumeForm,
    TwistedExteriorAlgebra.mkForm_empty_mul_basisForm,
    TwistedExteriorAlgebra.basisForm_mul_mkForm_empty, scaleAut_apply]

/-- Grassmann index type `{I : Finset (Fin n) // I.card = m}` for `m`-form dual bases. -/
abbrev TwistedDualIndex (n m : ℕ) : Type := {I : Finset (Fin n) // I.card = m}

/-- Primal `m`-form basis family `dx_I` on `twistedExteriorCalculus q hq`. -/
noncomputable def twistedOmegaFam {k : Type*} [CommRing k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) k) (hq : q.IsMultAntisymmetric) (m : ℕ)
    (idx : TwistedDualIndex n m) : (twistedExteriorCalculus q hq).Forms m :=
  ⟨TwistedExteriorAlgebra.basisForm q idx.1, by
    change TwistedExteriorAlgebra.basisForm q idx.1 ∈ exteriorGrade q m
    rw [mem_exteriorGrade_iff]
    intro I hI
    simp [show I ≠ idx.1 from fun h ↦ hI (h ▸ idx.2)]⟩

@[simp] theorem twistedOmegaFam_val {k : Type*} [CommRing k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) k) (hq : q.IsMultAntisymmetric) (m : ℕ)
    (idx : TwistedDualIndex n m) :
    (twistedOmegaFam q hq m idx).val = TwistedExteriorAlgebra.basisForm q idx.1 := by rfl

private lemma formVal_twistedOmegaFam {k : Type*} [CommRing k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) k) (hq : q.IsMultAntisymmetric) (m : ℕ)
    (idx : TwistedDualIndex n m) :
    formVal (twistedOmegaFam q hq m idx) = TwistedExteriorAlgebra.basisForm q idx.1 := rfl

/-- Complementary `(n - m)`-form dual basis family `(wedgeSign q Iᶜ I)⁻¹ • dx_{Iᶜ}` on
`twistedExteriorCalculus q hq`. -/
noncomputable def twistedOmegaBarFam {k : Type*} [CommRing k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) k) (hq : q.IsMultAntisymmetric) (m : ℕ)
    (idx : TwistedDualIndex n m) : (twistedExteriorCalculus q hq).Forms (n - m) :=
  (↑(wedgeSign_isUnit hq idx.1ᶜ idx.1).unit⁻¹ : k) •
    ⟨TwistedExteriorAlgebra.basisForm q idx.1ᶜ, by
      change TwistedExteriorAlgebra.basisForm q idx.1ᶜ ∈ exteriorGrade q (n - m)
      have hc : idx.1ᶜ.card = n - m := by rw [Finset.card_compl, Fintype.card_fin, idx.2]
      rw [← hc]
      exact basisForm_mem_exteriorGrade (q := q) idx.1ᶜ⟩

private lemma formVal_twistedOmegaBarFam {k : Type*} [CommRing k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) k) (hq : q.IsMultAntisymmetric) (m : ℕ)
    (idx : TwistedDualIndex n m) :
    formVal (twistedOmegaBarFam q hq m idx) =
      (↑(wedgeSign_isUnit hq idx.1ᶜ idx.1).unit⁻¹ : k) •
        TwistedExteriorAlgebra.basisForm q idx.1ᶜ :=
  formVal_smul_base _ _

@[simp] theorem twistedOmegaBarFam_val_field {k : Type*} [Field k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) k) (hq : q.IsMultAntisymmetric) (m : ℕ)
    (idx : TwistedDualIndex n m) :
    (twistedOmegaBarFam q hq m idx).val =
      (wedgeSign q idx.1ᶜ idx.1)⁻¹ • TwistedExteriorAlgebra.basisForm q idx.1ᶜ := by
  change formVal (twistedOmegaBarFam q hq m idx) = _
  rw [formVal_twistedOmegaBarFam]
  exact congrArg (· • _) (IsUnit.val_inv_mul (wedgeSign_isUnit hq idx.1ᶜ idx.1) |> fun h ↦
    mul_right_cancel₀ (wedgeSign_isUnit hq idx.1ᶜ idx.1).ne_zero
      (h.trans (inv_mul_cancel₀ (wedgeSign_isUnit hq idx.1ᶜ idx.1).ne_zero).symm))

/-- **Dual-basis theorem** for `twistedExteriorCalculus q hq`: the finite families
`twistedOmegaFam` and `twistedOmegaBarFam` satisfy both left and right dual-basis reconstruction
identities in every degree `k' ≤ n` (in particular for all `1 ≤ k' < n`) under standard Lean
axioms. -/
theorem dualBasis_twistedExteriorCalculus {k : Type*} [CommRing k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) k) (hq : q.IsMultAntisymmetric) {k' : ℕ} (hk' : k' ≤ n)
    (ω' : (twistedExteriorCalculus q hq).Forms k') :
    let C := twistedExteriorCalculus q hq
    let hω := isVolumeForm_topVolumeForm q hq
    ω' = (∑ i : TwistedDualIndex n k',
        op (C.volumeRightProj hω
          (C.formsCast (Nat.sub_add_cancel hk')
            (C.wedge (twistedOmegaBarFam q hq k' i) ω'))) •
          twistedOmegaFam q hq k' i) ∧
      ω' = (∑ j : TwistedDualIndex n (n - k'),
        ((C.volumeAut hω).symm
          (C.volumeRightProj hω
            (C.formsCast (Nat.add_sub_of_le hk')
              (C.wedge ω' (twistedOmegaFam q hq (n - k') j))))) •
          C.formsCast (Nat.sub_sub_self hk') (twistedOmegaBarFam q hq (n - k') j)) := by
  classical
  dsimp only
  let hω := isVolumeForm_topVolumeForm q hq
  have hω'_right : ω' = ∑ idx : TwistedDualIndex n k',
      op (ω'.val.coeffForm idx.1) • twistedOmegaFam q hq k' idx := by
    refine formVal_ext <| TwistedExteriorAlgebra.ext <| funext fun L ↦ ?_
    rw [coeffForm_formVal_sum, formVal_coeffForm]
    by_cases hL : L.card = k'
    · let idx₀ : TwistedDualIndex n k' := ⟨L, hL⟩
      rw [Finset.sum_eq_single idx₀]
      · rw [formVal_smul_right, formVal_twistedOmegaFam,
          TwistedExteriorAlgebra.basisForm_mul_mkForm_empty]
        simp [idx₀]
      · intro idx _ hne
        rw [formVal_smul_right, formVal_twistedOmegaFam,
          TwistedExteriorAlgebra.basisForm_mul_mkForm_empty]
        simp [show L ≠ idx.1 from fun h ↦ hne (Subtype.ext h.symm)]
      · intro hn; exact absurd (Finset.mem_univ idx₀) hn
    · rw [(mem_exteriorGrade_iff k' ω'.val).mp ω'.mem L hL]; symm
      refine Finset.sum_eq_zero fun idx _ ↦ ?_
      rw [formVal_smul_right, formVal_twistedOmegaFam,
        TwistedExteriorAlgebra.basisForm_mul_mkForm_empty]
      simp [show L ≠ idx.1 from fun h ↦ hL (h ▸ idx.2)]
  let R₁ : (twistedExteriorCalculus q hq).Forms k' →+ (twistedExteriorCalculus q hq).Forms k' :=
    { toFun := fun η ↦ ∑ i : TwistedDualIndex n k',
        op ((twistedExteriorCalculus q hq).volumeRightProj hω
          ((twistedExteriorCalculus q hq).formsCast (Nat.sub_add_cancel hk')
            ((twistedExteriorCalculus q hq).wedge (twistedOmegaBarFam q hq k' i) η))) •
          twistedOmegaFam q hq k' i
      map_zero' := by
        simp only [DifferentialCalculus.wedge_zero_right, map_zero, op_zero, zero_smul,
          Finset.sum_const_zero]
      map_add' := fun _ _ ↦ by
        simp only [DifferentialCalculus.wedge_add_right, map_add, op_add, add_smul,
          Finset.sum_add_distrib] }
  let R₂ : (twistedExteriorCalculus q hq).Forms k' →+ (twistedExteriorCalculus q hq).Forms k' :=
    { toFun := fun η ↦ ∑ j : TwistedDualIndex n (n - k'),
        (((twistedExteriorCalculus q hq).volumeAut hω).symm
          ((twistedExteriorCalculus q hq).volumeRightProj hω
            ((twistedExteriorCalculus q hq).formsCast (Nat.add_sub_of_le hk')
              ((twistedExteriorCalculus q hq).wedge η (twistedOmegaFam q hq (n - k') j))))) •
          (twistedExteriorCalculus q hq).formsCast (Nat.sub_sub_self hk')
            (twistedOmegaBarFam q hq (n - k') j)
      map_zero' := by
        simp only [DifferentialCalculus.wedge_zero_left, map_zero, zero_smul,
          Finset.sum_const_zero]
      map_add' := fun _ _ ↦ by
        simp only [DifferentialCalculus.wedge_add_left, map_add, add_smul, Finset.sum_add_distrib] }
  change ω' = R₁ ω' ∧ ω' = R₂ ω'
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [hω'_right]
    conv_rhs => rw [hω'_right, map_sum R₁]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    set b := ω'.val.coeffForm idx.1
    dsimp only [R₁, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Finset.sum_eq_single idx]
    · congr 2; symm
      have huniv : idx.1ᶜ ∪ idx.1 = Finset.univ := by ext x; simp
      rw [volumeRightProj_topVolumeForm_apply, ← formVal_coeffForm, formVal_formsCast,
        formVal_wedge, formVal_twistedOmegaBarFam, formVal_smul_right, formVal_twistedOmegaFam,
        TwistedExteriorAlgebra.basisForm_mul_mkForm_empty, smul_mul_assoc,
        basisForm_eq_mkForm q idx.1ᶜ, TwistedExteriorAlgebra.mkForm_mul_mkForm]
      simp only [disjoint_compl_left, ↓reduceIte, huniv, map_one, one_mul, smul_smul,
        TwistedExteriorAlgebra.coeffForm_mkForm, IsUnit.val_inv_mul, one_smul]
    · intro i _ hne
      have hnd : ¬Disjoint i.1ᶜ idx.1 := fun hd ↦ hne <| Subtype.ext
        (Finset.eq_of_subset_of_card_le
          (fun x hx ↦ by
            by_contra hni
            exact Finset.disjoint_left.mp hd (Finset.mem_compl.mpr hni) hx)
          (by rw [i.2, idx.2])).symm
      have hw0 : (twistedExteriorCalculus q hq).wedge (twistedOmegaBarFam q hq k' i)
          (op b • twistedOmegaFam q hq k' idx) = 0 := formVal_ext <| by
        rw [formVal_wedge, formVal_twistedOmegaBarFam, formVal_smul_right, formVal_twistedOmegaFam,
          formVal_zero, TwistedExteriorAlgebra.basisForm_mul_mkForm_empty, smul_mul_assoc,
          basisForm_eq_mkForm q i.1ᶜ]
        simp [TwistedExteriorAlgebra.mkForm_mul_mkForm, hnd]
      rw [hw0, map_zero, map_zero, op_zero, zero_smul]
    · intro hn; exact absurd (Finset.mem_univ idx) hn
  · have hω'_left : ω' = ∑ idx : TwistedDualIndex n k',
        ((scaleAut q hq idx.1).symm (ω'.val.coeffForm idx.1)) •
          twistedOmegaFam q hq k' idx := by
      conv_lhs => rw [hω'_right]
      refine Finset.sum_congr rfl fun idx _ ↦ formVal_ext ?_
      rw [formVal_smul_right, formVal_smul_left, formVal_twistedOmegaFam,
        TwistedExteriorAlgebra.basisForm_mul_mkForm_empty,
        TwistedExteriorAlgebra.mkForm_empty_mul_basisForm, ← scaleAut_apply q hq idx.1,
        AlgEquiv.apply_symm_apply]
    conv_lhs => rw [hω'_left]
    conv_rhs => rw [hω'_left, map_sum R₂]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    set a := (scaleAut q hq idx.1).symm (ω'.val.coeffForm idx.1)
    let j₀ : TwistedDualIndex n (n - k') :=
      ⟨idx.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, idx.2]⟩
    dsimp only [R₂, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Finset.sum_eq_single j₀]
    · have hw : (twistedExteriorCalculus q hq).formsCast (Nat.add_sub_of_le hk')
          ((twistedExteriorCalculus q hq).wedge (a • twistedOmegaFam q hq k' idx)
            (twistedOmegaFam q hq (n - k') j₀)) =
          wedgeSign q idx.1 idx.1ᶜ • (a • topVolumeForm q hq) := by
        rw [DifferentialCalculus.smul_wedge, DifferentialCalculus.formsCast_smul_left, smul_comm]
        refine congrArg (a • ·) (formVal_ext ?_)
        rw [formVal_formsCast, formVal_wedge, formVal_twistedOmegaFam, formVal_twistedOmegaFam,
          formVal_smul_base, formVal_topVolumeForm]
        simp [j₀, TwistedExteriorAlgebra.basisForm_mul_basisForm, disjoint_compl_right]
      have hproj : ((twistedExteriorCalculus q hq).volumeAut hω).symm
          ((twistedExteriorCalculus q hq).volumeRightProj hω
            ((twistedExteriorCalculus q hq).formsCast (Nat.add_sub_of_le hk')
              ((twistedExteriorCalculus q hq).wedge (a • twistedOmegaFam q hq k' idx)
                (twistedOmegaFam q hq (n - k') j₀)))) =
          wedgeSign q idx.1 idx.1ᶜ • a := by
        rw [hw, (twistedExteriorCalculus q hq).smul_eq_op_volumeAut_smul hω a,
          (twistedExteriorCalculus q hq).volumeRightProj_smul_base hω,
          (twistedExteriorCalculus q hq).volumeRightProj_op_smul hω, map_smul,
          AlgEquiv.symm_apply_apply]
      have hbar : (twistedExteriorCalculus q hq).formsCast (Nat.sub_sub_self hk')
          (twistedOmegaBarFam q hq (n - k') j₀) =
          (↑(wedgeSign_isUnit hq idx.1 idx.1ᶜ).unit⁻¹ : k) • twistedOmegaFam q hq k' idx :=
        formVal_ext <| by
          rw [formVal_formsCast, formVal_twistedOmegaBarFam, formVal_smul_base,
            formVal_twistedOmegaFam]
          simp only [j₀, compl_compl]
      rw [hproj, hbar, smul_assoc, smul_comm a, ← mul_smul,
        IsUnit.mul_val_inv (wedgeSign_isUnit hq idx.1 idx.1ᶜ), one_smul]
    · intro j _ hne
      have hnd : ¬Disjoint idx.1 j.1 := fun hd ↦ hne <| Subtype.ext <|
        Finset.eq_of_subset_of_card_le
          (fun x hx ↦ Finset.mem_compl.mpr fun hx_idx ↦ Finset.disjoint_left.mp hd hx_idx hx)
          (by rw [Finset.card_compl, Fintype.card_fin, idx.2, j.2])
      have hw0 : (twistedExteriorCalculus q hq).wedge (a • twistedOmegaFam q hq k' idx)
          (twistedOmegaFam q hq (n - k') j) = 0 := by
        rw [DifferentialCalculus.smul_wedge]
        refine smul_eq_zero_of_right a (formVal_ext ?_)
        rw [formVal_wedge, formVal_twistedOmegaFam, formVal_twistedOmegaFam, formVal_zero]
        simp [TwistedExteriorAlgebra.basisForm_mul_basisForm, hnd]
      rw [hw0, map_zero, map_zero, map_zero, zero_smul]
    · intro hn; exact absurd (Finset.mem_univ j₀) hn

/-- Over any nontrivial commutative ring `k`, `twistedExteriorCalculus q hq` is integrable in
dimension `n`, and its differential form modules are finitely generated and projective as both left
and right `QuantumAffineSpace q`-modules in every degree, under standard Lean axioms. -/
theorem isIntegrable_and_projective_twistedExteriorCalculus {k : Type*} [CommRing k] [Nontrivial k]
    {n : ℕ} (q : Matrix (Fin n) (Fin n) k) (hq : q.IsMultAntisymmetric) :
    (twistedExteriorCalculus q hq).IsIntegrable n ∧
      ∀ k' : ℕ,
        Module.Finite (QuantumAffineSpace q) ((twistedExteriorCalculus q hq).Forms k') ∧
          Module.Projective (QuantumAffineSpace q) ((twistedExteriorCalculus q hq).Forms k') ∧
          Module.Finite (QuantumAffineSpace q)ᵐᵒᵖ ((twistedExteriorCalculus q hq).Forms k') ∧
          Module.Projective (QuantumAffineSpace q)ᵐᵒᵖ
            ((twistedExteriorCalculus q hq).Forms k') :=
  isIntegrable_and_projective_of_dualBasis (isVolumeForm_topVolumeForm q hq)
    (twistedOmegaFam q hq) (twistedOmegaBarFam q hq) (hasDimension_twistedExteriorCalculus q hq)
    (fun _ _ hk ω' ↦ (dualBasis_twistedExteriorCalculus q hq hk.le ω').1)
    (fun _ _ hk ω' ↦ (dualBasis_twistedExteriorCalculus q hq hk.le ω').2)

/-- Over any nontrivial commutative ring `k`, `twistedExteriorCalculus q hq` is integrable in
dimension `n` under standard Lean axioms. -/
theorem isIntegrable_twistedExteriorCalculus {k : Type*} [CommRing k] [Nontrivial k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) k) (hq : q.IsMultAntisymmetric) :
    (twistedExteriorCalculus q hq).IsIntegrable n :=
  (isIntegrable_and_projective_twistedExteriorCalculus q hq).1

/-- Witness of failure of graded commutativity on `TwistedExteriorAlgebra` at `n = 2` and
`q = Matrix.of (fun i j ↦ if i = j then (1 : ℚ) else 2)`: `dx_1 ∧ dx_0 ≠ -(dx_0 ∧ dx_1)` under
standard Lean axioms. -/
theorem not_gradedCommutative_twistedExterior :
    let q : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦ if i = j then 1 else 2
    TwistedExteriorAlgebra.basisForm q {1} * TwistedExteriorAlgebra.basisForm q {0} ≠
      -(TwistedExteriorAlgebra.basisForm q {0} * TwistedExteriorAlgebra.basisForm q {1}) := by
  intro q hEq
  have hc := congrArg (fun ω : TwistedExteriorAlgebra q ↦
    QuantumAffineSpace.coeff 0 (ω.coeffForm {0, 1})) hEq
  have h10 : TwistedExteriorAlgebra.basisForm q {1} * TwistedExteriorAlgebra.basisForm q {0} =
      (-2 : ℚ) • TwistedExteriorAlgebra.basisForm q {0, 1} := by
    rw [TwistedExteriorAlgebra.basisForm_mul_basisForm,
      ite_eq_left_iff.mpr (fun hc ↦ absurd (by decide : Disjoint ({1} : Finset (Fin 2)) {0}) hc),
      show ({1} : Finset (Fin 2)) ∪ {0} = {0, 1} by decide]
    congr 1; rw [wedgeSign_def, Finset.prod_singleton,
      show ({0} : Finset (Fin 2)).filter (· < (1 : Fin 2)) = {0} by decide, Finset.prod_singleton]
    simp [q]
  have h01 : TwistedExteriorAlgebra.basisForm q {0} * TwistedExteriorAlgebra.basisForm q {1} =
      TwistedExteriorAlgebra.basisForm q {0, 1} := by
    rw [TwistedExteriorAlgebra.basisForm_mul_basisForm,
      ite_eq_left_iff.mpr (fun hc ↦ absurd (by decide : Disjoint ({0} : Finset (Fin 2)) {1}) hc),
      show ({0} : Finset (Fin 2)) ∪ {1} = {0, 1} by decide,
      show wedgeSign q {0} {1} = 1 by
        rw [wedgeSign_def, Finset.prod_singleton,
          show ({1} : Finset (Fin 2)).filter (· < (0 : Fin 2)) = ∅ by decide]; simp, one_smul]
  rw [h10, h01] at hc
  simp only [TwistedExteriorAlgebra.coeffForm_smul, TwistedExteriorAlgebra.coeffForm_neg,
    TwistedExteriorAlgebra.coeffForm_basisForm, ↓reduceIte, map_smul, map_neg,
    QuantumAffineSpace.coeff_one, smul_eq_mul, mul_one] at hc
  norm_num at hc

/-- Witness of failure of graded commutativity on the bundled `DifferentialCalculus`
`twistedExteriorCalculus` over `ℚ` (`q 0 1 = 2`, `q 1 0 = 2⁻¹`), under standard Lean axioms. -/
theorem not_gradedCommutative_twistedExteriorCalculus :
    ∃ (q : Matrix (Fin 2) (Fin 2) ℚ) (hq : q.IsMultAntisymmetric)
      (ω₀ ω₁ : (twistedExteriorCalculus q hq).Forms 1),
      (twistedExteriorCalculus q hq).wedge ω₁ ω₀ ≠
        -(twistedExteriorCalculus q hq).wedge ω₀ ω₁ := by
  let q : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j ↦ if i = j then 1 else if i < j then 2 else 2⁻¹
  have hq : q.IsMultAntisymmetric :=
    ⟨fun i ↦ by fin_cases i <;> simp [q], fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [q]⟩
  let ω₀ : (twistedExteriorCalculus q hq).Forms 1 :=
    ⟨TwistedExteriorAlgebra.basisForm q {0}, basisForm_mem_exteriorGrade (q := q) {0}⟩
  let ω₁ : (twistedExteriorCalculus q hq).Forms 1 :=
    ⟨TwistedExteriorAlgebra.basisForm q {1}, basisForm_mem_exteriorGrade (q := q) {1}⟩
  refine ⟨q, hq, ω₀, ω₁, fun hEq ↦ ?_⟩
  have hc := congrArg (fun η : (twistedExteriorCalculus q hq).Forms 2 ↦
    QuantumAffineSpace.coeff 0 ((formVal η).coeffForm {0, 1})) hEq
  have h10 : formVal ((twistedExteriorCalculus q hq).wedge ω₁ ω₀) =
      (-2 : ℚ) • TwistedExteriorAlgebra.basisForm q {0, 1} := by
    rw [formVal_wedge]
    change TwistedExteriorAlgebra.basisForm q {1} * TwistedExteriorAlgebra.basisForm q {0} = _
    rw [TwistedExteriorAlgebra.basisForm_mul_basisForm,
      ite_eq_left_iff.mpr (fun hc ↦ absurd (by decide : Disjoint ({1} : Finset (Fin 2)) {0}) hc),
      show ({1} : Finset (Fin 2)) ∪ {0} = {0, 1} by decide]
    congr 1; rw [wedgeSign_def, Finset.prod_singleton,
      show ({0} : Finset (Fin 2)).filter (· < (1 : Fin 2)) = {0} by decide, Finset.prod_singleton]
    simp [q]
  have h01 : formVal ((twistedExteriorCalculus q hq).wedge ω₀ ω₁) =
      TwistedExteriorAlgebra.basisForm q {0, 1} := by
    rw [formVal_wedge]
    change TwistedExteriorAlgebra.basisForm q {0} * TwistedExteriorAlgebra.basisForm q {1} = _
    rw [TwistedExteriorAlgebra.basisForm_mul_basisForm,
      ite_eq_left_iff.mpr (fun hc ↦ absurd (by decide : Disjoint ({0} : Finset (Fin 2)) {1}) hc),
      show ({0} : Finset (Fin 2)) ∪ {1} = {0, 1} by decide,
      show wedgeSign q {0} {1} = 1 by
        rw [wedgeSign_def, Finset.prod_singleton,
          show ({1} : Finset (Fin 2)).filter (· < (0 : Fin 2)) = ∅ by decide]; simp, one_smul]
  rw [formVal_neg, h10, h01] at hc
  simp only [TwistedExteriorAlgebra.coeffForm_smul, TwistedExteriorAlgebra.coeffForm_neg,
    TwistedExteriorAlgebra.coeffForm_basisForm, ↓reduceIte, map_smul, map_neg,
    QuantumAffineSpace.coeff_one, smul_eq_mul, mul_one] at hc
  norm_num at hc

end TwistedExteriorCalculus

end Papers.arxiv_2511_15113
