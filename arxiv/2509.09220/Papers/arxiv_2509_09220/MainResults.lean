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

public import Papers.arxiv_2509_09220.Preliminaries
public import PaperLib.Algebra.OreExtension.SkewPBW.Annihilator

/-!
# Section 3: Skew PBW Extensions Having Property `(a.c.)`

Formalization of Section 3 (`\label{MainResults}`, Theorems 3.2–3.5) of Herrera, Higuera, and
Rubiano, *On the annihilator condition for skew PBW extensions* (`arXiv:2509.09220v2`), together
with concrete domain and non-domain noncommutative witnesses showing joint non-vacuity of all
theorem hypothesis bundles.

## Main declarations

* `baerSA1Theorem` (and `baerSA1Theorem_left`): Theorem 3.2, transferring the right (and left)
  annihilator condition `(a.c.)`
  to `(Σ, Δ)`-compatible `(SA1)` skew PBW extensions of Baer rings.
* `Papers.arxiv_2509_09220.abelianNIppTheorem_right`,
  `abelianNIppTheorem_left`: Theorem 3.3, transferring right/left Property `(a.c.)` from an abelian
  right/left p.p. base ring under `(Σ, Δ)`-compatibility and `(SA1)` (generalizing the paper's
  `NI` hypothesis, which is derived in `isNI_of_isRightPP_of_isIdempotentCentral` and
  `isNI_of_isLeftPP_of_isIdempotentCentral`).
* `Papers.arxiv_2509_09220.bijectiveSPBWppTheorem_right`,
  `Papers.arxiv_2509_09220.bijectiveSPBWppTheorem_left` (and sharper
  `sigmaRigidPPTheorem_right`, `sigmaRigidPPTheorem_left` without bijectivity): Theorem 3.4,
  transferring right/left Property `(a.c.)` for bijective
  (and arbitrary) `Σ`-rigid skew PBW extensions over abelian right/left p.p. rings.
* `Papers.arxiv_2509_09220.pqBaerTheorem_right`,
  `Papers.arxiv_2509_09220.pqBaerTheorem_left`: Theorem 3.5,
  transferring right/left Property `(a.c.)` for bijective `(Σ, Δ)`-compatible skew PBW extensions
  of right/left p.q.-Baer rings.
* `Papers.arxiv_2509_09220.weylSPBW_satisfies_main_theorems` and
  `Papers.arxiv_2509_09220.pairWeylSPBW_satisfies_main_theorems`: joint non-vacuity witnesses
  on the first Weyl algebra `A₁(ℚ)` (domain base) and `(ℚ[X] × ℚ[X])[Y; id, (d/dX, 0)]`
  (non-domain reduced base, genuinely noncommutative).
-/

public section

namespace Papers.arxiv_2509_09220

open Ring SkewPBWExtension

universe u v

/-- Every abelian right p.p.-ring is reduced and therefore `NI`, showing that the `NI` hypothesis
in Theorems 3.3 and 3.4 follows automatically from `IsIdempotentCentral R` and `IsRightPP R`. -/
theorem isNI_of_isRightPP_of_isIdempotentCentral {R : Type u} [Ring R]
    [IsIdempotentCentral R] [IsRightPP R] : IsNI R := by
  have : IsReduced R := IsRightPP.isReduced_of_isIdempotentCentral
  infer_instance

/-- Every abelian left p.p.-ring is reduced and therefore `NI`, showing that the `NI` hypothesis
in Theorems 3.3 and 3.4 follows automatically from `IsIdempotentCentral R` and `IsLeftPP R`. -/
theorem isNI_of_isLeftPP_of_isIdempotentCentral {R : Type u} [Ring R]
    [IsIdempotentCentral R] [IsLeftPP R] : IsNI R := by
  have : IsReduced R := IsLeftPP.isReduced_of_isIdempotentCentral
  infer_instance

/-- **Theorem 3.2 (`\label{BaerSA1Theorem}`, `main.tex:359–362`)**: if `R` is a Baer ring and
`E : SkewPBWExtension R A n` is `(Σ, Δ)`-compatible and satisfies condition `(SA1)`, then `A`
satisfies right Property `(a.c.)`. -/
theorem baerSA1Theorem {R : Type u} {A : Type v} [Ring R] [Ring A] {n : ℕ}
    (E : SkewPBWExtension R A n) [IsBaer R] (hE : E.IsSigmaDeltaCompatible)
    (hSA1 : E.IsSA1) : HasRightAnnihilatorCondition A := by
  let _ : IsBaer A := hE.isBaer hSA1
  exact IsBaer.toHasRightAnnihilatorCondition

/-- Left-sided companion to `baerSA1Theorem`: since every Baer ring is left Baer by Kaplansky
symmetry, `A` also satisfies left Property `(a.c.)`. -/
theorem baerSA1Theorem_left {R : Type u} {A : Type v} [Ring R] [Ring A] {n : ℕ}
    (E : SkewPBWExtension R A n) [IsBaer R] (hE : E.IsSigmaDeltaCompatible)
    (hSA1 : E.IsSA1) : HasLeftAnnihilatorCondition A := by
  let _ : IsBaer A := hE.isBaer hSA1
  exact IsBaer.toHasLeftAnnihilatorCondition

/-- **Theorem 3.3 (`\label{AbelianNIppTheorem}`, `main.tex:380–384`, right)**: if `R` is an
abelian right p.p. ring (hence `NI` by `isNI_of_isRightPP_of_isIdempotentCentral`) and `E` is
`(Σ, Δ)`-compatible satisfying `(SA1)`, then `A` satisfies right Property `(a.c.)`. -/
theorem abelianNIppTheorem_right {R : Type u} {A : Type v} [Ring R] [Ring A] {n : ℕ}
    (E : SkewPBWExtension R A n) (hE : E.IsSigmaDeltaCompatible) (hSA1 : E.IsSA1)
    [IsIdempotentCentral R] [IsRightPP R] : HasRightAnnihilatorCondition A := by
  let _ : IsRightPP A := hE.isRightPP_of_isSA1 hSA1
  let _ : IsIdempotentCentral A := hE.isIdempotentCentral_of_isSA1 hSA1
  exact IsRightPP.toHasRightAnnihilatorCondition_of_isIdempotentCentral

/-- **Theorem 3.3 (`\label{AbelianNIppTheorem}`, `main.tex:380–384`, left)**: if `R` is an
abelian left p.p. ring (hence `NI` by `isNI_of_isLeftPP_of_isIdempotentCentral`) and `E` is
`(Σ, Δ)`-compatible satisfying `(SA1)`, then `A` satisfies left Property `(a.c.)`. -/
theorem abelianNIppTheorem_left {R : Type u} {A : Type v} [Ring R] [Ring A] {n : ℕ}
    (E : SkewPBWExtension R A n) (hE : E.IsSigmaDeltaCompatible) (hSA1 : E.IsSA1)
    [IsIdempotentCentral R] [IsLeftPP R] : HasLeftAnnihilatorCondition A := by
  let _ : IsLeftPP A := hE.isLeftPP_of_isSA1 hSA1
  let _ : IsIdempotentCentral A := hE.isIdempotentCentral_of_isSA1 hSA1
  exact IsLeftPP.toHasLeftAnnihilatorCondition_of_isIdempotentCentral

/-- Sharper form of Theorem 3.4 (right) following `main.tex:398–403` without requiring bijectivity:
`Σ`-rigidity implies `(Σ, Δ)`-compatibility and `(SA1)`, reducing to Theorem 3.3. -/
theorem sigmaRigidPPTheorem_right {R : Type u} {A : Type v} [Ring R] [Ring A] {n : ℕ}
    (E : SkewPBWExtension R A n) (hRig : E.IsSigmaRigid)
    [IsIdempotentCentral R] [IsRightPP R] : HasRightAnnihilatorCondition A :=
  abelianNIppTheorem_right E hRig.toIsSigmaDeltaCompatible hRig.isSA1

/-- Sharper form of Theorem 3.4 (left) following `main.tex:398–403` without requiring
bijectivity. -/
theorem sigmaRigidPPTheorem_left {R : Type u} {A : Type v} [Ring R] [Ring A] {n : ℕ}
    (E : SkewPBWExtension R A n) (hRig : E.IsSigmaRigid)
    [IsIdempotentCentral R] [IsLeftPP R] : HasLeftAnnihilatorCondition A :=
  abelianNIppTheorem_left E hRig.toIsSigmaDeltaCompatible hRig.isSA1

/-- **Theorem 3.4 (`\label{BijectiveSPBWppTheorem}`, `main.tex:392–396`, right)**: if `E` is a
bijective `Σ`-rigid skew PBW extension of an abelian right p.p. ring `R` (hence `NI`), then `A`
satisfies right Property `(a.c.)`. -/
theorem bijectiveSPBWppTheorem_right {R : Type u} {A : Type v} [Ring R] [Ring A] {n : ℕ}
    (E : SkewPBWExtension R A n) (hBij : E.IsBijective) (hRig : E.IsSigmaRigid)
    [IsIdempotentCentral R] [IsRightPP R] : HasRightAnnihilatorCondition A := by
  let _ : IsRightPQBaer R := IsRightPP.toIsRightPQBaer_of_isIdempotentCentral
  let _ : IsRightPQBaer A := hBij.isRightPQBaer hRig.toIsSigmaDeltaCompatible
  exact IsRightPQBaer.toHasRightAnnihilatorCondition

/-- **Theorem 3.4 (`\label{BijectiveSPBWppTheorem}`, `main.tex:392–396`, left)**: if `E` is a
bijective `Σ`-rigid skew PBW extension of an abelian left p.p. ring `R` (hence `NI`), then `A`
satisfies left Property `(a.c.)`. -/
theorem bijectiveSPBWppTheorem_left {R : Type u} {A : Type v} [Ring R] [Ring A] {n : ℕ}
    (E : SkewPBWExtension R A n) (hBij : E.IsBijective) (hRig : E.IsSigmaRigid)
    [IsIdempotentCentral R] [IsLeftPP R] : HasLeftAnnihilatorCondition A := by
  let _ : IsLeftPQBaer R := IsLeftPP.toIsLeftPQBaer_of_isIdempotentCentral
  let _ : IsLeftPQBaer A := hBij.isLeftPQBaer hRig.toIsSigmaDeltaCompatible
  exact IsLeftPQBaer.toHasLeftAnnihilatorCondition

/-- **Theorem 3.5 (`\label{pqBaerTheorem}`, `main.tex:418–422`, right)**: if `E` is a bijective
`(Σ, Δ)`-compatible skew PBW extension of a right p.q.-Baer ring `R`, then `A` satisfies right
Property `(a.c.)`. -/
theorem pqBaerTheorem_right {R : Type u} {A : Type v} [Ring R] [Ring A] {n : ℕ}
    (E : SkewPBWExtension R A n) (hBij : E.IsBijective) (hE : E.IsSigmaDeltaCompatible)
    [IsRightPQBaer R] : HasRightAnnihilatorCondition A := by
  let _ : IsRightPQBaer A := hBij.isRightPQBaer hE
  exact IsRightPQBaer.toHasRightAnnihilatorCondition

/-- **Theorem 3.5 (`\label{pqBaerTheorem}`, `main.tex:418–422`, left)**: if `E` is a bijective
`(Σ, Δ)`-compatible skew PBW extension of a left p.q.-Baer ring `R`, then `A` satisfies left
Property `(a.c.)`. -/
theorem pqBaerTheorem_left {R : Type u} {A : Type v} [Ring R] [Ring A] {n : ℕ}
    (E : SkewPBWExtension R A n) (hBij : E.IsBijective) (hE : E.IsSigmaDeltaCompatible)
    [IsLeftPQBaer R] : HasLeftAnnihilatorCondition A := by
  let _ : IsLeftPQBaer A := hBij.isLeftPQBaer hE
  exact IsLeftPQBaer.toHasLeftAnnihilatorCondition

section NonVacuityWitnesses

private theorem isBaer_prod {R₁ R₂ : Type*} [Ring R₁] [Ring R₂] [IsBaer R₁] [IsBaer R₂] :
    IsBaer (R₁ × R₂) := by
  rw [isBaer_iff]
  intro S _
  obtain ⟨e₁, he₁, hre₁⟩ := IsBaer.exists_isIdempotentElem_rightAnnihilator_all (Prod.fst '' S)
  obtain ⟨e₂, he₂, hre₂⟩ := IsBaer.exists_isIdempotentElem_rightAnnihilator_all (Prod.snd '' S)
  refine ⟨(e₁, e₂), (by ext <;> simp [he₁.eq, he₂.eq]), le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)⟩
  · rw [mem_span_singleton_op_iff_mul_eq_self (by ext <;> simp [he₁.eq, he₂.eq])]
    have hx₁ : x.1 ∈ Submodule.span R₁ᵐᵒᵖ {e₁} := by
      rw [← hre₁, mem_rightAnnihilator]
      rintro a ⟨s, hs, rfl⟩
      exact congr_arg Prod.fst (mem_rightAnnihilator.mp hx s hs)
    have hx₂ : x.2 ∈ Submodule.span R₂ᵐᵒᵖ {e₂} := by
      rw [← hre₂, mem_rightAnnihilator]
      rintro b ⟨s, hs, rfl⟩
      exact congr_arg Prod.snd (mem_rightAnnihilator.mp hx s hs)
    ext
    · exact (mem_span_singleton_op_iff_mul_eq_self he₁).mp hx₁
    · exact (mem_span_singleton_op_iff_mul_eq_self he₂).mp hx₂
  · rw [mem_span_singleton_op_iff_mul_eq_self (by ext <;> simp [he₁.eq, he₂.eq])] at hx
    rw [mem_rightAnnihilator]
    intro s hs
    have he₁_mem : e₁ ∈ rightAnnihilator (Prod.fst '' S) :=
      hre₁.symm ▸ Submodule.subset_span (Set.mem_singleton e₁)
    have he₂_mem : e₂ ∈ rightAnnihilator (Prod.snd '' S) :=
      hre₂.symm ▸ Submodule.subset_span (Set.mem_singleton e₂)
    have h1 : s.1 * e₁ = 0 := mem_rightAnnihilator.mp he₁_mem s.1 ⟨s, hs, rfl⟩
    have h2 : s.2 * e₂ = 0 := mem_rightAnnihilator.mp he₂_mem s.2 ⟨s, hs, rfl⟩
    have hx1 : e₁ * x.1 = x.1 := congr_arg Prod.fst hx
    have hx2 : e₂ * x.2 = x.2 := congr_arg Prod.snd hx
    ext
    · calc
        s.1 * x.1 = s.1 * (e₁ * x.1) := by rw [hx1]
        _ = (s.1 * e₁) * x.1 := (mul_assoc _ _ _).symm
        _ = 0 := by rw [h1, zero_mul]
    · calc
        s.2 * x.2 = s.2 * (e₂ * x.2) := by rw [hx2]
        _ = (s.2 * e₂) * x.2 := (mul_assoc _ _ _).symm
        _ = 0 := by rw [h2, zero_mul]

/-- Joint non-vacuity witness for Theorems 3.2–3.5 on the first Weyl algebra `A₁(ℚ)` over `ℚ[X]`:
every theorem's hypotheses are simultaneously satisfied, yielding right and left Property `(a.c.)`
on a genuinely noncommutative ring. -/
theorem weylSPBW_satisfies_main_theorems :
    IsBaer (Polynomial ℚ) ∧ IsIdempotentCentral (Polynomial ℚ) ∧ IsNI (Polynomial ℚ) ∧
      IsRightPP (Polynomial ℚ) ∧ IsLeftPP (Polynomial ℚ) ∧
      IsRightPQBaer (Polynomial ℚ) ∧ IsLeftPQBaer (Polynomial ℚ) ∧
      weylSPBW.IsBijective ∧ weylSPBW.IsSigmaRigid ∧
      weylSPBW.IsSigmaDeltaCompatible ∧ weylSPBW.IsSA1 ∧
      HasRightAnnihilatorCondition WeylAlgebra ∧ HasLeftAnnihilatorCondition WeylAlgebra ∧
      TauCeti.OreExtension.X (σ := AlgHom.id ℚ (Polynomial ℚ)) (δ := weylDerivation) *
          TauCeti.OreExtension.C Polynomial.X ≠
        TauCeti.OreExtension.C Polynomial.X *
          TauCeti.OreExtension.X (σ := AlgHom.id ℚ (Polynomial ℚ)) (δ := weylDerivation) := by
  have h1 : IsBaer (Polynomial ℚ) := inferInstance
  have h2 : IsIdempotentCentral (Polynomial ℚ) := inferInstance
  have h3 : IsNI (Polynomial ℚ) := inferInstance
  have h4 : IsRightPP (Polynomial ℚ) := inferInstance
  have h5 : IsLeftPP (Polynomial ℚ) := inferInstance
  have h6 : IsRightPQBaer (Polynomial ℚ) := inferInstance
  have h7 : IsLeftPQBaer (Polynomial ℚ) := inferInstance
  refine ⟨h1, h2, h3, h4, h5, h6, h7, weylSPBW_isBijective, weylSPBW_isSigmaRigid,
    weylSPBW_isSigmaDeltaCompatible, weylSPBW_isSA1,
    baerSA1Theorem weylSPBW weylSPBW_isSigmaDeltaCompatible weylSPBW_isSA1,
    baerSA1Theorem_left weylSPBW weylSPBW_isSigmaDeltaCompatible weylSPBW_isSA1,
    weylAlgebra_noncommutative⟩

/-- Non-domain joint non-vacuity witness for Theorems 3.2–3.5 on the Ore extension
`(ℚ[X] × ℚ[X])[Y; id, (d/dX, 0)]`: the base ring has nontrivial zero-divisors, is Baer,
abelian, and NI, and the extension is bijective, `Σ`-rigid, `(Σ, Δ)`-compatible, `(SA1)`,
genuinely noncommutative, and satisfies right and left Property `(a.c.)`. -/
theorem pairWeylSPBW_satisfies_main_theorems :
    ∃ (δ : TauCeti.SigmaDerivation (AlgHom.id ℚ (Polynomial ℚ × Polynomial ℚ)))
      (E : SkewPBWExtension (Polynomial ℚ × Polynomial ℚ)
        (TauCeti.OreExtension (AlgHom.id ℚ (Polynomial ℚ × Polynomial ℚ)) δ) 1),
      ((1, 0) : Polynomial ℚ × Polynomial ℚ) ≠ 0 ∧
      ((0, 1) : Polynomial ℚ × Polynomial ℚ) ≠ 0 ∧
      ((1, 0) : Polynomial ℚ × Polynomial ℚ) * (0, 1) = 0 ∧
      IsBaer (Polynomial ℚ × Polynomial ℚ) ∧
      IsIdempotentCentral (Polynomial ℚ × Polynomial ℚ) ∧
      IsNI (Polynomial ℚ × Polynomial ℚ) ∧
      E.IsBijective ∧ E.IsSigmaRigid ∧ E.IsSigmaDeltaCompatible ∧ E.IsSA1 ∧
      HasRightAnnihilatorCondition
        (TauCeti.OreExtension (AlgHom.id ℚ (Polynomial ℚ × Polynomial ℚ)) δ) ∧
      HasLeftAnnihilatorCondition
        (TauCeti.OreExtension (AlgHom.id ℚ (Polynomial ℚ × Polynomial ℚ)) δ) ∧
      TauCeti.OreExtension.X (σ := AlgHom.id ℚ (Polynomial ℚ × Polynomial ℚ)) (δ := δ) *
          TauCeti.OreExtension.C (Polynomial.X, 0) ≠
        TauCeti.OreExtension.C (Polynomial.X, 0) *
          TauCeti.OreExtension.X (σ := AlgHom.id ℚ (Polynomial ℚ × Polynomial ℚ)) (δ := δ) := by
  let δ : TauCeti.SigmaDerivation (AlgHom.id ℚ (Polynomial ℚ × Polynomial ℚ)) :=
    { toFun := fun p ↦ (Polynomial.derivative p.1, 0)
      map_add' := fun p q ↦ by simp
      map_smul' := fun c p ↦ by simp
      leibniz' := fun p q ↦ by
        ext <;> simp [Polynomial.derivative_mul, add_comm]
      map_one' := by simp }
  let _ : IsBaer (Polynomial ℚ × Polynomial ℚ) := isBaer_prod
  let _ : IsIdempotentCentral (Polynomial ℚ × Polynomial ℚ) := inferInstance
  let _ : IsNI (Polynomial ℚ × Polynomial ℚ) := inferInstance
  let A₂ := TauCeti.OreExtension (AlgHom.id ℚ (Polynomial ℚ × Polynomial ℚ)) δ
  let hinj : Function.Injective (AlgHom.id ℚ (Polynomial ℚ × Polynomial ℚ)) := Function.injective_id
  let E : SkewPBWExtension (Polynomial ℚ × Polynomial ℚ) A₂ 1 :=
    SkewPBWExtension.ofOreExtension (AlgHom.id ℚ (Polynomial ℚ × Polynomial ℚ)) hinj δ
  have hBij : E.IsBijective :=
    (ofOreExtension_isBijective_iff (AlgHom.id ℚ (Polynomial ℚ × Polynomial ℚ)) hinj δ).mpr
      Function.bijective_id
  have hDeriv : E.IsDerivationType := by
    rw [isDerivationType_iff]
    intro i p
    dsimp only [E]
    rw [ofOreExtension_sigma (AlgHom.id ℚ (Polynomial ℚ × Polynomial ℚ)) hinj δ i]
    rfl
  have hRig : E.IsSigmaRigid := by
    rw [isSigmaRigid_iff]
    intro p α hp
    have hfix : E.sigmaPow α p = p := by
      rw [sigmaPow_def]
      induction List.finRange 1 with
      | nil => rfl
      | cons i xs ih =>
        rw [List.foldr_cons, RingHom.comp_apply, ih, RingHom.coe_pow]
        have hid : ∀ k : ℕ, (E.sigma i)^[k] p = p := fun k ↦ by
          induction k with
          | zero => rfl
          | succ k ihk =>
            rw [Function.iterate_succ_apply', (isDerivationType_iff E).mp hDeriv i _, ihk]
        exact hid (α i)
    rw [hfix] at hp
    have h1 : p.1 * p.1 = 0 := congr_arg Prod.fst hp
    have h2 : p.2 * p.2 = 0 := congr_arg Prod.snd hp
    apply Prod.ext
    · exact IsReduced.eq_zero p.1 ⟨2, by rw [sq, h1]⟩
    · exact IsReduced.eq_zero p.2 ⟨2, by rw [sq, h2]⟩
  have hSDC : E.IsSigmaDeltaCompatible := hRig.toIsSigmaDeltaCompatible
  have hSA1 : E.IsSA1 := hRig.isSA1
  have hnoncomm :
      TauCeti.OreExtension.X (σ := AlgHom.id ℚ (Polynomial ℚ × Polynomial ℚ)) (δ := δ) *
          TauCeti.OreExtension.C (Polynomial.X, 0) ≠
        TauCeti.OreExtension.C (Polynomial.X, 0) *
          TauCeti.OreExtension.X (σ := AlgHom.id ℚ (Polynomial ℚ × Polynomial ℚ)) (δ := δ) := by
    intro h
    have hc := congr_arg (fun z : A₂ ↦ TauCeti.OreExtension.coeff z 0) h
    rw [TauCeti.OreExtension.coeff_X_mul_zero, TauCeti.OreExtension.coeff_C,
      ← pow_one (TauCeti.OreExtension.X (σ := AlgHom.id ℚ (Polynomial ℚ × Polynomial ℚ))
        (δ := δ)),
      TauCeti.OreExtension.C_mul_X_pow_eq_monomial, TauCeti.OreExtension.coeff_monomial] at hc
    simp only [↓reduceIte] at hc
    have hc1 := congr_arg Prod.fst hc
    have hδ1 : (δ (Polynomial.X, (0 : Polynomial ℚ))).1 = 1 := Polynomial.derivative_X
    rw [hδ1] at hc1
    exact one_ne_zero hc1
  exact ⟨δ, E, by simp, by simp, by simp, isBaer_prod, inferInstance, inferInstance,
    hBij, hRig, hSDC, hSA1, baerSA1Theorem E hSDC hSA1, baerSA1Theorem_left E hSDC hSA1,
    hnoncomm⟩

end NonVacuityWitnesses

end Papers.arxiv_2509_09220
