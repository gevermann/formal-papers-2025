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
public import Papers.arxiv_2509_09220.Examples.Ambiskew

import Mathlib.Tactic.FinCases

/-!
# Example 2: SPBW Structure and Property `(a.c.)` for Ambiskew Polynomial Rings

Formalization of the skew PBW extension realization `R(B, σ, c, p) ≅ σ(B)⟨y, x⟩`, Property
`(a.c.)` transfer theorems (via Theorems 3.2–3.5), and concrete noncommutative witness over
`ℚ[X]` for Jordan's ambiskew polynomial rings (`main.tex:474–483`) of Herrera, Higuera, and
Rubiano, *On the annihilator condition for skew PBW extensions* (`arXiv:2509.09220v2`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2509_09220.ambiskewAltSPBW`, `Papers.arxiv_2509_09220.ambiskewSPBW`:
  2-indeterminate skew PBW extension structure `σ(B)⟨y, x⟩` on `R(B, σ, c, p)`, with
  bijectivity, endomorphism type, `Δ`-compatibility, and characterizations of `Σ`-compatibility,
  `Σ`-rigidity, and `(SA1)`.
* Property `(a.c.)` transfer theorems via Theorems 3.2–3.5:
  `ambiskewRing_hasRightAnnihilatorCondition_of_isBaer`,
  `ambiskewRing_hasLeftAnnihilatorCondition_of_isBaer`,
  `ambiskewRing_hasRightAnnihilatorCondition_of_isRightPP`,
  `ambiskewRing_hasLeftAnnihilatorCondition_of_isLeftPP`,
  `ambiskewRing_hasRightAnnihilatorCondition_of_isSigmaRigid_of_isRightPP`,
  `ambiskewRing_hasLeftAnnihilatorCondition_of_isSigmaRigid_of_isLeftPP`,
  `ambiskewRing_hasRightAnnihilatorCondition_of_isRightPQBaer`,
  `ambiskewRing_hasLeftAnnihilatorCondition_of_isLeftPQBaer`.
* `Papers.arxiv_2509_09220.ratPolyAmbiskew_satisfies_main_theorems`:
  concrete noncommutative ambiskew witness over `ℚ[X]` satisfying all hypotheses and conclusions.
-/

public section

namespace Papers.arxiv_2509_09220

open Ring SkewPBWExtension TauCeti.OreExtension

section SPBWStructure

variable {k : Type*} {B : Type*} [CommRing k] [CommRing B] [Algebra k B]

private theorem alt_monomial_term (σ : B ≃ₐ[k] B) (c : B) (p : kˣ)
    (α : Fin 2 → ℕ) (r : B) :
    (ambiskewAltEmbedB σ c p).toRingHom r *
        (List.ofFn fun i : Fin 2 ↦
          (![ambiskewAltY σ c p, ambiskewAltX σ c p] i) ^ α i).prod =
      monomial (α 1) (monomial (α 0) r) := by
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Fin.succ_zero_eq_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, List.prod_cons, List.prod_nil, mul_one,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ambiskewAltEmbedB_apply, ambiskewAltY_def,
    ambiskewAltX_def]
  rw [← CRingHom_eq_C (a := X), ← map_pow, CRingHom_eq_C, ← mul_assoc, ← C_mul,
    C_mul_X_pow_eq_monomial, C_mul_X_pow_eq_monomial]

private theorem alt_double_coeff_finsupp_sum (σ : B ≃ₐ[k] B) (c : B) (p : kˣ)
    (d : (Fin 2 → ℕ) →₀ B) (i j : ℕ) :
    (coeff (coeff (d.sum fun α r ↦
      monomial (σ := (ambiskewAltEndo σ p).toAlgHom) (δ := ambiskewAltDeriv σ c p)
        (α 1) (monomial (α 0) r)) j) i) = d ![i, j] := by
  rw [Finsupp.sum, finsetSum_coeff, finsetSum_coeff]
  have hterm : ∀ α : Fin 2 → ℕ,
      coeff (coeff (monomial (σ := (ambiskewAltEndo σ p).toAlgHom)
        (δ := ambiskewAltDeriv σ c p) (α 1) (monomial (α 0) (d α))) j) i =
        if α = ![i, j] then d α else 0 := fun α ↦ by
    rw [TauCeti.OreExtension.coeff_monomial]
    by_cases h1 : α 1 = j
    · subst h1
      simp only [↓reduceIte, TauCeti.OreExtension.coeff_monomial]
      by_cases h0 : α 0 = i
      · subst h0
        have heq : α = ![α 0, α 1] := by
          ext t
          fin_cases t <;> rfl
        simp [← heq]
      · have hne : α ≠ ![i, α 1] := fun h ↦ h0 (by simpa using congrFun h 0)
        simp [h0, hne]
    · have hne : α ≠ ![i, j] := fun h ↦ h1 (by simpa using congrFun h 1)
      simp [h1, hne]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · exact (Finsupp.notMem_support_iff.mp hmem).symm

/-- Direct 2-indeterminate SPBW extension structure `σ(B)⟨y, x⟩` on `AmbiskewAlt B σ c p`,
ordered by `var 0 = y`, `var 1 = x` (`main.tex:474`). -/
noncomputable def ambiskewAltSPBW (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) [Nontrivial B] :
    SkewPBWExtension B (AmbiskewAlt B σ c p) 2 where
  toRingHom := (ambiskewAltEmbedB σ c p).toRingHom
  injective_toRingHom := by
    intro a b h
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ambiskewAltEmbedB_apply] at h
    simp only [← CRingHom_eq_C] at h
    exact CRingHom_injective (CRingHom_injective h)
  var := ![ambiskewAltY σ c p, ambiskewAltX σ c p]
  existsUnique_finsupp_sum f := by
    let S : Finset (Fin 2 → ℕ) :=
      f.toFinsupp.support.biUnion fun j ↦
        (f.coeff j).toFinsupp.support.image fun i ↦ ![i, j]
    let d : (Fin 2 → ℕ) →₀ B := Finsupp.onFinset S (fun α ↦ (f.coeff (α 1)).coeff (α 0))
      fun α hα ↦ Finset.mem_biUnion.mpr ⟨α 1,
        Finsupp.mem_support_iff.mpr fun h0 ↦ hα (by
          rw [← coeff_def] at h0
          rw [h0, TauCeti.OreExtension.coeff_zero]),
        Finset.mem_image.mpr ⟨α 0,
          Finsupp.mem_support_iff.mpr (by rw [← coeff_def]; exact hα),
          by ext t; fin_cases t <;> rfl⟩⟩
    refine ⟨d, ?_, ?_⟩
    · simp_rw [alt_monomial_term]
      ext j i
      exact (alt_double_coeff_finsupp_sum σ c p d i j).symm
    · intro d' hd'
      simp_rw [alt_monomial_term] at hd'
      ext α
      have hα := congrArg (fun g : AmbiskewAlt B σ c p ↦ (g.coeff (α 1)).coeff (α 0)) hd'
      rw [alt_double_coeff_finsupp_sum] at hα
      have heq : ![α 0, α 1] = α := by ext t; fin_cases t <;> rfl
      simpa [d, heq] using hα.symm
  comm_var_scalar i r hr := by
    fin_cases i
    · refine ⟨σ r, fun h0 ↦ hr (σ.injective (h0.trans (map_zero σ).symm)), 0, ?_⟩
      simp [ambiskewAlt_rel_yb]
    · refine ⟨σ.symm r, fun h0 ↦ hr (σ.symm.injective (h0.trans (map_zero σ.symm).symm)), 0, ?_⟩
      simp [ambiskewAlt_rel_xb]
  comm_var_var i j := by
    have hsmul : ∀ (a : k) (z : AmbiskewAlt B σ c p),
        ambiskewAltEmbedB σ c p (algebraMap k B a) * z = a • z := fun a z ↦ by
      rw [AlgHom.commutes, ← Algebra.smul_def]
    fin_cases i <;> fin_cases j <;> dsimp
    · exact ⟨1, one_ne_zero, 0, fun _ ↦ 0, by simp⟩
    · refine ⟨algebraMap k B ((p⁻¹ : kˣ) : k),
        (Units.map (algebraMap k B : k →* B) p⁻¹).isUnit.ne_zero,
        -(((p⁻¹ : kˣ) : k) • c), fun _ ↦ 0, ?_⟩
      rw [Fin.sum_univ_two]
      dsimp
      rw [hsmul, ambiskewAlt_rel_xy]
      simp only [map_zero, zero_mul, add_zero, map_neg, map_smul]
      abel
    · refine ⟨algebraMap k B (p : k),
        (Units.map (algebraMap k B : k →* B) p).isUnit.ne_zero,
        c, fun _ ↦ 0, ?_⟩
      rw [Fin.sum_univ_two]
      dsimp
      rw [hsmul, ambiskewAlt_rel_yx]
      simp only [map_zero, zero_mul, add_zero]
      abel
    · exact ⟨1, one_ne_zero, 0, fun _ ↦ 0, by simp⟩

/-- The canonical 2-indeterminate skew PBW extension structure `σ(B)⟨y, x⟩` on Jordan's ambiskew
polynomial ring `R(B, σ, c, p)` (`main.tex:474`), obtained by transporting `ambiskewAltSPBW` along
`ambiskewAltEquiv`. -/
noncomputable def ambiskewSPBW (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) [Nontrivial B] :
    SkewPBWExtension B (AmbiskewRing B σ c p) 2 :=
  (ambiskewAltSPBW σ c p).ringEquiv (RingEquiv.refl B) (ambiskewAltEquiv σ c p).toRingEquiv

private theorem ambiskewAltSPBW_toRingHom (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) [Nontrivial B] :
    (ambiskewAltSPBW σ c p).toRingHom = (ambiskewAltEmbedB σ c p).toRingHom := by
  rw [ambiskewAltSPBW]

private theorem ambiskewAltSPBW_var_zero (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) [Nontrivial B] :
    (ambiskewAltSPBW σ c p).var 0 = ambiskewAltY σ c p := by
  rw [ambiskewAltSPBW]
  rfl

private theorem ambiskewAltSPBW_var_one (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) [Nontrivial B] :
    (ambiskewAltSPBW σ c p).var 1 = ambiskewAltX σ c p := by
  rw [ambiskewAltSPBW]
  rfl

private theorem ambiskewAltSPBW_sigma_zero (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) [Nontrivial B] :
    (ambiskewAltSPBW σ c p).sigma 0 = (σ : B →+* B) := by
  refine ((ambiskewAltSPBW σ c p).sigma_delta_unique 0 (σ : B →+* B) 0 fun r ↦ ?_).1.symm
  rw [ambiskewAltSPBW_var_zero, ambiskewAltSPBW_toRingHom]
  simpa using ambiskewAlt_rel_yb σ c p r

private theorem ambiskewAltSPBW_sigma_one (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) [Nontrivial B] :
    (ambiskewAltSPBW σ c p).sigma 1 = (σ.symm : B →+* B) := by
  refine ((ambiskewAltSPBW σ c p).sigma_delta_unique 1 (σ.symm : B →+* B) 0 fun r ↦ ?_).1.symm
  rw [ambiskewAltSPBW_var_one, ambiskewAltSPBW_toRingHom]
  simpa using ambiskewAlt_rel_xb σ c p r

private theorem ambiskewAltSPBW_delta_zero (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) [Nontrivial B] :
    (ambiskewAltSPBW σ c p).delta 0 = 0 := by
  ext r
  refine ((ambiskewAltSPBW σ c p).sigma_delta_unique 0 (σ : B →+* B) 0 fun s ↦ ?_).2 r |>.symm
  rw [ambiskewAltSPBW_var_zero, ambiskewAltSPBW_toRingHom]
  simpa using ambiskewAlt_rel_yb σ c p s

private theorem ambiskewAltSPBW_delta_one (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) [Nontrivial B] :
    (ambiskewAltSPBW σ c p).delta 1 = 0 := by
  ext r
  refine ((ambiskewAltSPBW σ c p).sigma_delta_unique 1 (σ.symm : B →+* B) 0 fun s ↦ ?_).2 r
    |>.symm
  rw [ambiskewAltSPBW_var_one, ambiskewAltSPBW_toRingHom]
  simpa using ambiskewAlt_rel_xb σ c p s

private theorem ambiskewAltSPBW_commCoeff_zero_one (σ : B ≃ₐ[k] B) (c : B) (p : kˣ)
    [Nontrivial B] :
    (ambiskewAltSPBW σ c p).commCoeff 0 1 = algebraMap k B ((p⁻¹ : kˣ) : k) := by
  let E := ambiskewAltSPBW σ c p
  let α₀ : Fin 2 → ℕ := Pi.single 0 1 + Pi.single 1 1
  have hne : α₀ ≠ 0 := fun h ↦ by simpa [α₀] using congrFun h 0
  have hxy : E.var 1 * E.var 0 =
      E.toRingHom (algebraMap k B ((p⁻¹ : kˣ) : k)) * E.monomial α₀ +
        E.toRingHom (-(((p⁻¹ : kˣ) : k) • c)) := by
    rw [E.monomial_pair_of_lt (by decide : (0 : Fin 2) < 1), ambiskewAltSPBW_var_zero,
      ambiskewAltSPBW_var_one, ambiskewAltSPBW_toRingHom]
    simp [ambiskewAlt_rel_xy, Algebra.smul_def, sub_eq_add_neg]
  rw [E.commCoeff_def]
  have hc := congrArg (fun g ↦ E.coeff g α₀) hxy
  simpa [α₀, hne] using hc

/-- The scalar ring homomorphism of `ambiskewSPBW` is `ambiskewEmbedB`. -/
@[simp]
theorem ambiskewSPBW_toRingHom (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) [Nontrivial B] :
    (ambiskewSPBW σ c p).toRingHom = (ambiskewEmbedB σ c p).toRingHom := by
  ext b
  simp [ambiskewSPBW, ambiskewAltSPBW_toRingHom]

/-- The first indeterminate (`var 0`) of `ambiskewSPBW` is `ambiskewY`. -/
@[simp]
theorem ambiskewSPBW_var_zero (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) [Nontrivial B] :
    (ambiskewSPBW σ c p).var 0 = ambiskewY σ c p := by
  simp [ambiskewSPBW, ambiskewAltSPBW_var_zero]

/-- The second indeterminate (`var 1`) of `ambiskewSPBW` is `ambiskewX`. -/
@[simp]
theorem ambiskewSPBW_var_one (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) [Nontrivial B] :
    (ambiskewSPBW σ c p).var 1 = ambiskewX σ c p := by
  simp [ambiskewSPBW, ambiskewAltSPBW_var_one]

/-- The first structure endomorphism (`sigma 0`) of `ambiskewSPBW` is `σ`. -/
@[simp]
theorem ambiskewSPBW_sigma_zero (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) [Nontrivial B] :
    (ambiskewSPBW σ c p).sigma 0 = (σ : B →+* B) := by
  ext b
  simp [ambiskewSPBW, ambiskewAltSPBW_sigma_zero]

/-- The second structure endomorphism (`sigma 1`) of `ambiskewSPBW` is `σ.symm`. -/
@[simp]
theorem ambiskewSPBW_sigma_one (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) [Nontrivial B] :
    (ambiskewSPBW σ c p).sigma 1 = (σ.symm : B →+* B) := by
  ext b
  simp [ambiskewSPBW, ambiskewAltSPBW_sigma_one]

/-- The first skew derivation (`delta 0`) of `ambiskewSPBW` is `0`. -/
@[simp]
theorem ambiskewSPBW_delta_zero (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) [Nontrivial B] :
    (ambiskewSPBW σ c p).delta 0 = 0 := by
  ext b
  simp [ambiskewSPBW, ambiskewAltSPBW_delta_zero]

/-- The second skew derivation (`delta 1`) of `ambiskewSPBW` is `0`. -/
@[simp]
theorem ambiskewSPBW_delta_one (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) [Nontrivial B] :
    (ambiskewSPBW σ c p).delta 1 = 0 := by
  ext b
  simp [ambiskewSPBW, ambiskewAltSPBW_delta_one]

/-- The commutation coefficient `commCoeff 0 1` of `ambiskewSPBW` is `algebraMap k B (p⁻¹ : kˣ)`. -/
@[simp]
theorem ambiskewSPBW_commCoeff_zero_one (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) [Nontrivial B] :
    (ambiskewSPBW σ c p).commCoeff 0 1 = algebraMap k B ((p⁻¹ : kˣ) : k) := by
  simp [ambiskewSPBW, ambiskewAltSPBW_commCoeff_zero_one]

/-- `ambiskewSPBW` is always a bijective skew PBW extension. -/
theorem ambiskewSPBW_isBijective (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) [Nontrivial B] :
    (ambiskewSPBW σ c p).IsBijective := by
  rw [isBijective_iff]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, ambiskewSPBW_sigma_zero]
      exact σ.bijective
    · simp only [Fin.mk_one, Fin.isValue, ambiskewSPBW_sigma_one]
      exact σ.symm.bijective
  · fin_cases i <;> fin_cases j <;> dsimp at hij ⊢
    · exact absurd hij (by decide)
    · rw [ambiskewSPBW_commCoeff_zero_one]
      exact (Units.map (algebraMap k B : k →* B) p⁻¹).isUnit
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)

/-- `ambiskewSPBW` is of endomorphism type (`δ₀ = δ₁ = 0`). -/
theorem ambiskewSPBW_isEndomorphismType (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) [Nontrivial B] :
    (ambiskewSPBW σ c p).IsEndomorphismType := by
  rw [isEndomorphismType_def]
  intro i
  fin_cases i
  · exact ambiskewSPBW_delta_zero σ c p
  · exact ambiskewSPBW_delta_one σ c p

/-- `ambiskewSPBW` is always `Δ`-compatible. -/
theorem ambiskewSPBW_isDeltaCompatible (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) [Nontrivial B] :
    (ambiskewSPBW σ c p).IsDeltaCompatible := by
  rw [isDeltaCompatible_iff_forall_index]
  intro a b i hab
  fin_cases i <;> simp

/-- `ambiskewSPBW` is `Σ`-compatible if and only if `a * σ b = 0 ↔ a * b = 0` for all `a, b : B`.
-/
theorem ambiskewSPBW_isSigmaCompatible_iff (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) [Nontrivial B] :
    (ambiskewSPBW σ c p).IsSigmaCompatible ↔ ∀ a b : B, a * σ b = 0 ↔ a * b = 0 := by
  rw [isSigmaCompatible_iff_forall_index]
  refine ⟨fun h a b ↦ ?_, fun h a b i ↦ ?_⟩
  · simpa [ambiskewSPBW_sigma_zero] using h a b 0
  · fin_cases i
    · simpa using h a b
    · simp only [Fin.mk_one, Fin.isValue, ambiskewSPBW_sigma_one, RingHom.coe_coe]
      simpa using (h a (σ.symm b)).symm

/-- `ambiskewSPBW` is `(Σ, Δ)`-compatible if and only if `a * σ b = 0 ↔ a * b = 0` for all
`a, b : B`. -/
theorem ambiskewSPBW_isSigmaDeltaCompatible_iff (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) [Nontrivial B] :
    (ambiskewSPBW σ c p).IsSigmaDeltaCompatible ↔ ∀ a b : B, a * σ b = 0 ↔ a * b = 0 := by
  rw [isSigmaDeltaCompatible_iff, ambiskewSPBW_isSigmaCompatible_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, ambiskewSPBW_isDeltaCompatible σ c p⟩⟩

/-- `ambiskewSPBW` is `Σ`-rigid if and only if `a * σ a = 0 → a = 0` for all `a : B`. -/
theorem ambiskewSPBW_isSigmaRigid_iff (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) [Nontrivial B] :
    (ambiskewSPBW σ c p).IsSigmaRigid ↔ ∀ a : B, a * σ a = 0 → a = 0 := by
  rw [isSigmaRigid_iff_forall_index]
  refine ⟨fun h a ha ↦ ?_, fun h a i ha ↦ ?_⟩
  · have h0 := h a 0
    rw [ambiskewSPBW_sigma_zero] at h0
    exact h0 ha
  · fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, ambiskewSPBW_sigma_zero, RingHom.coe_coe] at ha
      exact h a ha
    · simp only [Fin.mk_one, Fin.isValue, ambiskewSPBW_sigma_one, RingHom.coe_coe] at ha
      apply h a
      have hmap := congrArg σ ha
      rw [map_mul, σ.apply_symm_apply, map_zero, mul_comm] at hmap
      exact hmap

/-- Over a reduced commutative base ring `B`, `(Σ, Δ)`-compatibility of `ambiskewSPBW` yields both
`Σ`-rigidity and condition `(SA1)`. -/
theorem ambiskewSPBW_isSA1_of_isSigmaCompatible_of_isReduced (σ : B ≃ₐ[k] B) (c : B) (p : kˣ)
    [Nontrivial B] [IsReduced B] (hσ : ∀ a b : B, a * σ b = 0 ↔ a * b = 0) :
    (ambiskewSPBW σ c p).IsSA1 :=
  (((ambiskewSPBW_isSigmaDeltaCompatible_iff σ c p).mpr hσ).isSigmaRigid_of_isReduced).isSA1

/-- Over a commutative integral domain `B`, `ambiskewSPBW` is unconditionally `Σ`-rigid and
satisfies `(SA1)`. -/
theorem ambiskewSPBW_isSigmaRigid_of_isDomain (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) [IsDomain B] :
    (ambiskewSPBW σ c p).IsSigmaRigid :=
  (ambiskewSPBW_isSigmaRigid_iff σ c p).mpr fun a ha ↦ by
    rcases mul_eq_zero.mp ha with rfl | hσa
    · rfl
    · exact σ.injective (hσa.trans (map_zero σ).symm)

end SPBWStructure

section PropertyACApplications

variable {k : Type*} {B : Type*} [CommRing k] [CommRing B] [Nontrivial B] [Algebra k B]

/-- **Theorem 3.2 applied to `R(B, σ, c, p)` (`main.tex:474–475`, right)**: if `B` is Baer and
`ambiskewSPBW σ c p` is `(Σ, Δ)`-compatible and `(SA1)`, then `R(B, σ, c, p)` has right Property
`(a.c.)` (the source paper writes `R` as a minor typo for the base ring `B`). -/
theorem ambiskewRing_hasRightAnnihilatorCondition_of_isBaer (σ : B ≃ₐ[k] B) (c : B) (p : kˣ)
    [IsBaer B] (hSDC : (ambiskewSPBW σ c p).IsSigmaDeltaCompatible)
    (hSA1 : (ambiskewSPBW σ c p).IsSA1) :
    HasRightAnnihilatorCondition (AmbiskewRing B σ c p) :=
  baerSA1Theorem (ambiskewSPBW σ c p) hSDC hSA1

/-- **Theorem 3.2 applied to `R(B, σ, c, p)` (`main.tex:474–475`, left)**: if `B` is Baer and
`ambiskewSPBW σ c p` is `(Σ, Δ)`-compatible and `(SA1)`, then `R(B, σ, c, p)` has left Property
`(a.c.)`. -/
theorem ambiskewRing_hasLeftAnnihilatorCondition_of_isBaer (σ : B ≃ₐ[k] B) (c : B) (p : kˣ)
    [IsBaer B] (hSDC : (ambiskewSPBW σ c p).IsSigmaDeltaCompatible)
    (hSA1 : (ambiskewSPBW σ c p).IsSA1) :
    HasLeftAnnihilatorCondition (AmbiskewRing B σ c p) :=
  baerSA1Theorem_left (ambiskewSPBW σ c p) hSDC hSA1

/-- **Theorem 3.3 applied to `R(B, σ, c, p)` (`main.tex:475–477`, right)**: if `B` is right p.p.
(and commutative, hence abelian and `NI`) and `ambiskewSPBW σ c p` is `(Σ, Δ)`-compatible and
`(SA1)`, then `R(B, σ, c, p)` has right Property `(a.c.)`. -/
theorem ambiskewRing_hasRightAnnihilatorCondition_of_isRightPP (σ : B ≃ₐ[k] B) (c : B) (p : kˣ)
    [IsRightPP B] (hSDC : (ambiskewSPBW σ c p).IsSigmaDeltaCompatible)
    (hSA1 : (ambiskewSPBW σ c p).IsSA1) :
    HasRightAnnihilatorCondition (AmbiskewRing B σ c p) :=
  abelianNIppTheorem_right (ambiskewSPBW σ c p) hSDC hSA1

/-- **Theorem 3.3 applied to `R(B, σ, c, p)` (`main.tex:475–477`, left)**: if `B` is left p.p.
(and commutative, hence abelian and `NI`) and `ambiskewSPBW σ c p` is `(Σ, Δ)`-compatible and
`(SA1)`, then `R(B, σ, c, p)` has left Property `(a.c.)`. -/
theorem ambiskewRing_hasLeftAnnihilatorCondition_of_isLeftPP (σ : B ≃ₐ[k] B) (c : B) (p : kˣ)
    [IsLeftPP B] (hSDC : (ambiskewSPBW σ c p).IsSigmaDeltaCompatible)
    (hSA1 : (ambiskewSPBW σ c p).IsSA1) :
    HasLeftAnnihilatorCondition (AmbiskewRing B σ c p) :=
  abelianNIppTheorem_left (ambiskewSPBW σ c p) hSDC hSA1

/-- **Theorem 3.4 applied to `R(B, σ, c, p)` (`main.tex:477–479`, right)**: since `ambiskewSPBW` is
always bijective, if `B` is right p.p. (hence abelian and `NI`) and `ambiskewSPBW σ c p` is
`Σ`-rigid, then `R(B, σ, c, p)` has right Property `(a.c.)`. -/
theorem ambiskewRing_hasRightAnnihilatorCondition_of_isSigmaRigid_of_isRightPP
    (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) [IsRightPP B]
    (hRig : (ambiskewSPBW σ c p).IsSigmaRigid) :
    HasRightAnnihilatorCondition (AmbiskewRing B σ c p) :=
  bijectiveSPBWppTheorem_right (ambiskewSPBW σ c p) (ambiskewSPBW_isBijective σ c p) hRig

/-- **Theorem 3.4 applied to `R(B, σ, c, p)` (`main.tex:477–479`, left)**: since `ambiskewSPBW` is
always bijective, if `B` is left p.p. (hence abelian and `NI`) and `ambiskewSPBW σ c p` is
`Σ`-rigid, then `R(B, σ, c, p)` has left Property `(a.c.)`. -/
theorem ambiskewRing_hasLeftAnnihilatorCondition_of_isSigmaRigid_of_isLeftPP
    (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) [IsLeftPP B]
    (hRig : (ambiskewSPBW σ c p).IsSigmaRigid) :
    HasLeftAnnihilatorCondition (AmbiskewRing B σ c p) :=
  bijectiveSPBWppTheorem_left (ambiskewSPBW σ c p) (ambiskewSPBW_isBijective σ c p) hRig

/-- **Theorem 3.5 applied to `R(B, σ, c, p)` (`main.tex:480–482`, right)**: since `ambiskewSPBW` is
always bijective, if `B` is right p.q.-Baer and `ambiskewSPBW σ c p` is `(Σ, Δ)`-compatible, then
`R(B, σ, c, p)` has right Property `(a.c.)`. -/
theorem ambiskewRing_hasRightAnnihilatorCondition_of_isRightPQBaer
    (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) [IsRightPQBaer B]
    (hSDC : (ambiskewSPBW σ c p).IsSigmaDeltaCompatible) :
    HasRightAnnihilatorCondition (AmbiskewRing B σ c p) :=
  pqBaerTheorem_right (ambiskewSPBW σ c p) (ambiskewSPBW_isBijective σ c p) hSDC

/-- **Theorem 3.5 applied to `R(B, σ, c, p)` (`main.tex:480–482`, left)**: since `ambiskewSPBW` is
always bijective, if `B` is left p.q.-Baer and `ambiskewSPBW σ c p` is `(Σ, Δ)`-compatible, then
`R(B, σ, c, p)` has left Property `(a.c.)`. -/
theorem ambiskewRing_hasLeftAnnihilatorCondition_of_isLeftPQBaer
    (σ : B ≃ₐ[k] B) (c : B) (p : kˣ) [IsLeftPQBaer B]
    (hSDC : (ambiskewSPBW σ c p).IsSigmaDeltaCompatible) :
    HasLeftAnnihilatorCondition (AmbiskewRing B σ c p) :=
  pqBaerTheorem_left (ambiskewSPBW σ c p) (ambiskewSPBW_isBijective σ c p) hSDC

end PropertyACApplications

section ConcreteWitness

/-- The `ℚ`-algebra automorphism `X ↦ 2 * X` on `Polynomial ℚ`. -/
noncomputable def ratPolyScaleAut : Polynomial ℚ ≃ₐ[ℚ] Polynomial ℚ :=
  AlgEquiv.ofAlgHom
    (Polynomial.aeval (Polynomial.C (2 : ℚ) * Polynomial.X))
    (Polynomial.aeval (Polynomial.C (2⁻¹ : ℚ) * Polynomial.X))
    (Polynomial.algHom_ext <| by
      simp only [AlgHom.coe_comp, Function.comp_apply, Polynomial.aeval_X, AlgHom.coe_id,
        id_eq, map_mul, Polynomial.aeval_C, ← Polynomial.C_eq_algebraMap]
      rw [← mul_assoc, ← Polynomial.C_mul]
      norm_num)
    (Polynomial.algHom_ext <| by
      simp only [AlgHom.coe_comp, Function.comp_apply, Polynomial.aeval_X, AlgHom.coe_id,
        id_eq, map_mul, Polynomial.aeval_C, ← Polynomial.C_eq_algebraMap]
      rw [← mul_assoc, ← Polynomial.C_mul]
      norm_num)

/-- Action of `ratPolyScaleAut` on `Polynomial.X`. -/
@[simp]
theorem ratPolyScaleAut_X : ratPolyScaleAut Polynomial.X = (2 : ℚ) • Polynomial.X := by
  simp [ratPolyScaleAut, Polynomial.smul_eq_C_mul]

/-- Concrete noncommutative ambiskew witness over `ℚ[X]` with `σ(X) = 2 X`, `c = X`, and `p = 2`:
`R(ℚ[X], σ, X, 2)` is noncommutative, bijective, `Σ`-rigid, `(Σ, Δ)`-compatible, `(SA1)`, and
satisfies both right and left Property `(a.c.)`. -/
theorem ratPolyAmbiskew_satisfies_main_theorems :
    let p : ℚˣ := Units.mk0 2 (by norm_num)
    let E := ambiskewSPBW ratPolyScaleAut Polynomial.X p
    IsBaer (Polynomial ℚ) ∧ IsIdempotentCentral (Polynomial ℚ) ∧ IsNI (Polynomial ℚ) ∧
      IsRightPP (Polynomial ℚ) ∧ IsLeftPP (Polynomial ℚ) ∧
      IsRightPQBaer (Polynomial ℚ) ∧ IsLeftPQBaer (Polynomial ℚ) ∧
      E.IsBijective ∧ E.IsSigmaRigid ∧ E.IsSigmaDeltaCompatible ∧ E.IsSA1 ∧
      HasRightAnnihilatorCondition (AmbiskewRing (Polynomial ℚ) ratPolyScaleAut Polynomial.X p) ∧
      HasLeftAnnihilatorCondition (AmbiskewRing (Polynomial ℚ) ratPolyScaleAut Polynomial.X p) ∧
      ambiskewY ratPolyScaleAut Polynomial.X p * ambiskewX ratPolyScaleAut Polynomial.X p ≠
        ambiskewX ratPolyScaleAut Polynomial.X p * ambiskewY ratPolyScaleAut Polynomial.X p := by
  let p : ℚˣ := Units.mk0 2 (by norm_num)
  let E := ambiskewSPBW ratPolyScaleAut Polynomial.X p
  have hBij : E.IsBijective := ambiskewSPBW_isBijective ratPolyScaleAut Polynomial.X p
  have hRig : E.IsSigmaRigid := ambiskewSPBW_isSigmaRigid_of_isDomain ratPolyScaleAut Polynomial.X p
  have hSDC : E.IsSigmaDeltaCompatible := hRig.toIsSigmaDeltaCompatible
  have hSA1 : E.IsSA1 := hRig.isSA1
  have hnoncomm :
      ambiskewY ratPolyScaleAut Polynomial.X p * ambiskewX ratPolyScaleAut Polynomial.X p ≠
        ambiskewX ratPolyScaleAut Polynomial.X p * ambiskewY ratPolyScaleAut Polynomial.X p := by
    intro h
    have hrel := ambiskew_rel_yx ratPolyScaleAut Polynomial.X p
    rw [← h] at hrel
    have hc0 := congrArg (fun z : AmbiskewRing (Polynomial ℚ) ratPolyScaleAut Polynomial.X p ↦
      coeff z 0) hrel
    have hlhs : ambiskewY ratPolyScaleAut Polynomial.X p *
          ambiskewX ratPolyScaleAut Polynomial.X p -
        (p : ℚ) • (ambiskewY ratPolyScaleAut Polynomial.X p *
          ambiskewX ratPolyScaleAut Polynomial.X p) =
        -(ambiskewY ratPolyScaleAut Polynomial.X p *
          ambiskewX ratPolyScaleAut Polynomial.X p) := by
      have hp2 : (p : ℚ) = 1 + 1 := by norm_num [p]
      rw [hp2, add_smul, one_smul]
      abel
    rw [hlhs, ambiskewY_def, ambiskewX_def, ambiskewEmbedB_apply] at hc0
    have hprod : (X : AmbiskewRing (Polynomial ℚ) ratPolyScaleAut Polynomial.X p) * C X =
        TauCeti.OreExtension.monomial 1 ((p : ℚ) • X) + C (C Polynomial.X) := by
      rw [X_mul_C]
      simp [← C_mul_X_pow_eq_monomial]
    have hzero : coeff (-(X * C (X : AmbiskewInner (Polynomial ℚ) ratPolyScaleAut) :
        AmbiskewRing (Polynomial ℚ) ratPolyScaleAut Polynomial.X p)) 0 =
        coeff (C (C Polynomial.X) :
          AmbiskewRing (Polynomial ℚ) ratPolyScaleAut Polynomial.X p) 0 := hc0
    rw [TauCeti.OreExtension.coeff_neg, hprod, TauCeti.OreExtension.coeff_add, coeff_C,
      TauCeti.OreExtension.coeff_monomial] at hzero
    simp only [one_ne_zero, ↓reduceIte, zero_add] at hzero
    have hcoeff0 := congrArg (fun s : AmbiskewInner (Polynomial ℚ) ratPolyScaleAut ↦ coeff s 0)
      hzero
    simp only [TauCeti.OreExtension.coeff_neg, coeff_C, ↓reduceIte] at hcoeff0
    have hcoeff1 := congrArg (fun q : Polynomial ℚ ↦ q.coeff 1) hcoeff0
    simp only [Polynomial.coeff_neg, Polynomial.coeff_X_one] at hcoeff1
    norm_num at hcoeff1
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hBij, hRig, hSDC, hSA1,
    ambiskewRing_hasRightAnnihilatorCondition_of_isBaer ratPolyScaleAut Polynomial.X p hSDC hSA1,
    ambiskewRing_hasLeftAnnihilatorCondition_of_isBaer ratPolyScaleAut Polynomial.X p hSDC hSA1,
    hnoncomm⟩

end ConcreteWitness

end Papers.arxiv_2509_09220
