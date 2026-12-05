module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Guyot, Samuel Jaques, "On the
   Addressability Problem on CSS Codes", arXiv:2502.13889, https://arxiv.org/abs/2502.13889,
   DOI: https://doi.org/10.22331/q-2026-06-30-2145. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_13889.Splitting

import Mathlib.Tactic.FinCases

/-!
# Addressability Transfer on Splitting CSS Codes (Section 3, Proposition `prop:split-code-params`)

This module formalizes bullet 3 of Proposition `prop:split-code-params` (`main.tex:448-457`) of
Jérôme Guyot and Samuel Jaques, *On the Addressability Problem on CSS Codes* (`arXiv:2502.13889`):

## Main definitions

* `prodLogicalBasis`: product CSS logical basis on a split code `Q` from logical bases on `Q|_h`
  and `Q|_hᶜ`.
* `extendUnitary`: extension of a unitary on a subset `h` of physical qudits by identity on `hᶜ`.

## Main results

* `split_single_qubit_addressable`: single-qudit (`p = 1`) addressability transfers from `Q|_h` and
  `Q|_hᶜ` to `Q`.
* `split_partial_addressable_left`: partial addressability of any `p`-qudit gate transfers from a
  split block `Q|_h` to `Q`.
* `counterexample_split_two_qubit_not_addressable`: counterexample refuting the literal multi-qubit
  (`p ≥ 2`) addressability transfer claim for block-local circuits (`U₁ ⊗ U₂` cannot implement a
  cross-split `CNOT`).
-/

public section

namespace Papers.arxiv_2502_13889

open scoped Matrix BigOperators
open InformationTheory Coding TauCeti

section ProdBasis

variable {F mX mZ ι : Type*} [Field F] [Fintype ι] [DecidableEq ι] [Fintype mX] [Fintype mZ]

/-- Combine logical bases `B₁` on `Q|_h` and `B₂` on `Q|_hᶜ` into a product logical basis on `Q`. -/
noncomputable def prodLogicalBasis {Q : CSSCode F mX mZ ι} {h : Finset ι}
    (hs : CSSCodeSplitsOn Q h)
    (B₁ : CSSLogicalBasis (restrictCSSCode Q h hs))
    (B₂ : CSSLogicalBasis (restrictCSSCode Q hᶜ hs.compl)) :
    CSSLogicalBasis Q :=
  let e : Fin Q.logicalDim ≃
      Fin (restrictCSSCode Q h hs).logicalDim ⊕ Fin (restrictCSSCode Q hᶜ hs.compl).logicalDim :=
    (finCongr (logicalDim_split Q h hs)).trans finSumFinEquiv.symm
  { xLog := fun i ↦ match e i with
      | .inl i₁ => extendByZero h (B₁.xLog i₁)
      | .inr i₂ => extendByZero hᶜ (B₂.xLog i₂)
    zLog := fun j ↦ match e j with
      | .inl j₁ => extendByZero h (B₁.zLog j₁)
      | .inr j₂ => extendByZero hᶜ (B₂.zLog j₂)
    xLog_mem := fun i ↦ by
      cases hi : e i with
      | inl i₁ => exact (mem_restrictCSSCode_zCode_iff Q h hs _).mp (B₁.xLog_mem i₁)
      | inr i₂ => exact (mem_restrictCSSCode_zCode_iff Q hᶜ hs.compl _).mp (B₂.xLog_mem i₂)
    zLog_mem := fun j ↦ by
      cases hj : e j with
      | inl j₁ => exact (mem_restrictCSSCode_xCode_iff Q h hs _).mp (B₁.zLog_mem j₁)
      | inr j₂ => exact (mem_restrictCSSCode_xCode_iff Q hᶜ hs.compl _).mp (B₂.zLog_mem j₂)
    dot_xLog_zLog := fun i j ↦ by
      cases hi : e i with
      | inl i₁ =>
        cases hj : e j with
        | inl j₁ =>
          have hdot : extendByZero h (B₁.xLog i₁) ⬝ᵥ extendByZero h (B₁.zLog j₁) =
              B₁.xLog i₁ ⬝ᵥ B₁.zLog j₁ := by
            simp only [dotProduct]
            calc
              ∑ x : ι, extendByZero h (B₁.xLog i₁) x * extendByZero h (B₁.zLog j₁) x
                  = ∑ x ∈ h, extendByZero h (B₁.xLog i₁) x * extendByZero h (B₁.zLog j₁) x := by
                      rw [← Finset.sum_subset (Finset.subset_univ h)]
                      intro x _ hx; simp [hx]
              _ = ∑ x : {x : ι // x ∈ h}, B₁.xLog i₁ x * B₁.zLog j₁ x := by
                    rw [← Finset.sum_coe_sort h]
                    exact Finset.sum_congr rfl fun x _ ↦ by simp [x.2]
          rw [hdot, B₁.dot_xLog_zLog]
          have hiff : i₁ = j₁ ↔ i = j := by
            constructor
            · intro heq; subst heq; exact e.injective (hi.trans hj.symm)
            · intro heq; subst heq; exact Sum.inl.inj (hi.symm.trans hj)
          by_cases h1 : i₁ = j₁
          · simp [h1, hiff.mp h1]
          · simp [h1, mt hiff.mpr h1]
        | inr j₂ =>
          have hne : i ≠ j := fun heq ↦ by subst heq; exact Sum.inl_ne_inr (hi.symm.trans hj)
          simp only [hne, ↓reduceIte, dotProduct]
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          by_cases hx : x ∈ h
          · have hnx : x ∉ hᶜ := by simpa using hx
            simp [hx, hnx]
          · simp [hx]
      | inr i₂ =>
        cases hj : e j with
        | inl j₁ =>
          have hne : i ≠ j := fun heq ↦ by subst heq; exact Sum.inr_ne_inl (hi.symm.trans hj)
          simp only [hne, ↓reduceIte, dotProduct]
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          by_cases hx : x ∈ h
          · have hnx : x ∉ hᶜ := by simpa using hx
            simp [hx, hnx]
          · simp [hx]
        | inr j₂ =>
          have hdot : extendByZero hᶜ (B₂.xLog i₂) ⬝ᵥ extendByZero hᶜ (B₂.zLog j₂) =
              B₂.xLog i₂ ⬝ᵥ B₂.zLog j₂ := by
            simp only [dotProduct]
            calc
              ∑ x : ι, extendByZero hᶜ (B₂.xLog i₂) x * extendByZero hᶜ (B₂.zLog j₂) x
                  = ∑ x ∈ hᶜ, extendByZero hᶜ (B₂.xLog i₂) x *
                      extendByZero hᶜ (B₂.zLog j₂) x := by
                      rw [← Finset.sum_subset (Finset.subset_univ hᶜ)]
                      intro x _ hx; simp [hx]
              _ = ∑ x : {x : ι // x ∈ hᶜ}, B₂.xLog i₂ x * B₂.zLog j₂ x := by
                    rw [← Finset.sum_coe_sort hᶜ]
                    exact Finset.sum_congr rfl fun x _ ↦ by simp [x.2]
          rw [hdot, B₂.dot_xLog_zLog]
          have hiff : i₂ = j₂ ↔ i = j := by
            constructor
            · intro heq; subst heq; exact e.injective (hi.trans hj.symm)
            · intro heq; subst heq; exact Sum.inr.inj (hi.symm.trans hj)
          by_cases h2 : i₂ = j₂
          · simp [h2, hiff.mp h2]
          · simp [h2, mt hiff.mpr h2] }

private lemma prodLogicalBasis_xLog_apply {Q : CSSCode F mX mZ ι} {h : Finset ι}
    (hs : CSSCodeSplitsOn Q h)
    (B₁ : CSSLogicalBasis (restrictCSSCode Q h hs))
    (B₂ : CSSLogicalBasis (restrictCSSCode Q hᶜ hs.compl))
    (i : Fin Q.logicalDim) :
    (prodLogicalBasis hs B₁ B₂).xLog i =
      match ((finCongr (logicalDim_split Q h hs)).trans finSumFinEquiv.symm) i with
      | .inl i₁ => extendByZero h (B₁.xLog i₁)
      | .inr i₂ => extendByZero hᶜ (B₂.xLog i₂) :=
  rfl

private lemma prodLogicalBasis_xLog_inl {Q : CSSCode F mX mZ ι} {h : Finset ι}
    (hs : CSSCodeSplitsOn Q h)
    (B₁ : CSSLogicalBasis (restrictCSSCode Q h hs))
    (B₂ : CSSLogicalBasis (restrictCSSCode Q hᶜ hs.compl))
    (a : Fin (restrictCSSCode Q h hs).logicalDim) :
    (prodLogicalBasis hs B₁ B₂).xLog
      (((finCongr (logicalDim_split Q h hs)).trans finSumFinEquiv.symm).symm (.inl a)) =
      extendByZero h (B₁.xLog a) := by
  rw [prodLogicalBasis_xLog_apply, Equiv.apply_symm_apply]

private lemma prodLogicalBasis_xLog_inr {Q : CSSCode F mX mZ ι} {h : Finset ι}
    (hs : CSSCodeSplitsOn Q h)
    (B₁ : CSSLogicalBasis (restrictCSSCode Q h hs))
    (B₂ : CSSLogicalBasis (restrictCSSCode Q hᶜ hs.compl))
    (b : Fin (restrictCSSCode Q hᶜ hs.compl).logicalDim) :
    (prodLogicalBasis hs B₁ B₂).xLog
      (((finCongr (logicalDim_split Q h hs)).trans finSumFinEquiv.symm).symm (.inr b)) =
      extendByZero hᶜ (B₂.xLog b) := by
  rw [prodLogicalBasis_xLog_apply, Equiv.apply_symm_apply]

end ProdBasis

section PlaceTrans

variable {F : Type*} [Fintype F]

/-- Functoriality of `placeUnitary` along a composition of tuple embeddings. -/
theorem placeUnitary_trans {p k₁ k : ℕ} (t : Fin p ↪ Fin k₁) (emb : Fin k₁ ↪ Fin k)
    (U : UnitaryOp F (Fin p)) :
    placeUnitary emb (placeUnitary t U) = placeUnitary (t.trans emb) U := by
  classical
  ext φ z
  rw [placeUnitary_apply_sum, placeUnitary_apply_sum]
  have hterm : ∀ x : Fin k₁ → F,
      (placeUnitary t U (EuclideanSpace.single x (1 : ℂ))).ofLp (z ∘ emb) =
        if ∀ r, r ∉ Finset.univ.image t → (z ∘ emb) r = x r then
          (U (EuclideanSpace.single (x ∘ t) (1 : ℂ))).ofLp ((z ∘ emb) ∘ t)
        else 0 := by
    intro x; rw [placeUnitary_apply_sum]
    split_ifs with hout
    · have hmerg : ∀ b : Fin p → F, mergeTuple t b (z ∘ emb) = x ↔ b = x ∘ t := fun b ↦ by
        constructor
        · intro hm; rw [← hm]; simp
        · intro hb; subst hb; ext r
          by_cases hr : r ∈ Finset.univ.image t
          · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hr; simp
          · rw [mergeTuple_apply_not_mem t _ _ hr, hout r hr]
      simp_rw [PiLp.single_apply, hmerg, mul_ite, mul_one, mul_zero]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · refine Finset.sum_eq_zero fun b _ ↦ ?_
      push Not at hout; obtain ⟨r, hr, hrne⟩ := hout
      have hne : mergeTuple t b (z ∘ emb) ≠ x := fun hm ↦ hrne (by
        have := congrFun hm r; rwa [mergeTuple_apply_not_mem t b _ hr] at this)
      simp [hne]
  simp_rw [hterm, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  let f : (Fin p → F) ↪ (Fin k₁ → F) :=
    ⟨fun b ↦ mergeTuple t b (z ∘ emb), fun b₁ b₂ hb ↦ by
      have := congrArg (· ∘ t) hb; simpa using this⟩
  have hfilt : Finset.univ.filter (fun x : Fin k₁ → F ↦
      ∀ r, r ∉ Finset.univ.image t → (z ∘ emb) r = x r) = Finset.univ.map f := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hx
      refine ⟨x ∘ t, ?_⟩
      ext r; change mergeTuple t (x ∘ t) (z ∘ emb) r = x r
      by_cases hr : r ∈ Finset.univ.image t
      · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hr; simp
      · rw [mergeTuple_apply_not_mem t _ _ hr, hx r hr]
    · rintro ⟨b, rfl⟩ r hr; exact (mergeTuple_apply_not_mem t b _ hr).symm
  rw [hfilt, Finset.sum_map]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have h1 : f b ∘ t = b := mergeTuple_comp_emb t b (z ∘ emb)
  have h2 : mergeTuple emb (f b) z = mergeTuple (t.trans emb) b z := by
    ext j
    by_cases hj : j ∈ Finset.univ.image (t.trans emb)
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hj
      change mergeTuple emb (f b) z (emb (t a)) = mergeTuple (t.trans emb) b z ((t.trans emb) a)
      rw [mergeTuple_apply_emb, mergeTuple_apply_emb]
      exact mergeTuple_apply_emb t b (z ∘ emb) a
    · rw [mergeTuple_apply_not_mem (t.trans emb) b z hj]
      by_cases hj' : j ∈ Finset.univ.image emb
      · obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hj'
        have hr : r ∉ Finset.univ.image t := by
          intro hm; obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hm
          exact hj (Finset.mem_image_of_mem (t.trans emb) (Finset.mem_univ a))
        rw [mergeTuple_apply_emb]
        exact mergeTuple_apply_not_mem t b (z ∘ emb) hr
      · rw [mergeTuple_apply_not_mem emb (f b) z hj']
  rw [h1, h2]; rfl

end PlaceTrans

section ExtendUnitary

variable {F ι : Type*} [Fintype F] [Fintype ι] [DecidableEq ι]

/-- Extend a unitary on `h` to a unitary on `ι` acting as identity on `hᶜ`. -/
noncomputable def extendUnitary (h : Finset ι) (U : UnitaryOp F {i : ι // i ∈ h}) :
    UnitaryOp F ι :=
  let e : {i : ι // i ∈ h} ≃ Fin h.card := (Fintype.equivFinOfCardEq (Fintype.card_coe h))
  let eι : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let emb : Fin h.card ↪ Fin (Fintype.card ι) :=
    ⟨fun a ↦ eι (e.symm a).1, fun _ _ hab ↦ e.symm.injective (Subtype.ext (eι.injective hab))⟩
  let reidxH : QuditSpace F {i : ι // i ∈ h} ≃ₗᵢ[ℂ] QuditSpace F (Fin h.card) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.arrowCongr e (Equiv.refl F))
  let reidxι : QuditSpace F ι ≃ₗᵢ[ℂ] QuditSpace F (Fin (Fintype.card ι)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.arrowCongr eι (Equiv.refl F))
  (reidxι.trans (placeUnitary emb ((reidxH.symm.trans U).trans reidxH))).trans reidxι.symm

/-- Matrix-entry formula for `extendUnitary h U`: acts as `U` on `h`-coordinates and identity
outside `h`. -/
theorem extendUnitary_apply_sum [DecidableEq F] (h : Finset ι) (U : UnitaryOp F {i : ι // i ∈ h})
    (ψ : QuditSpace F ι) (y : ι → F) :
    (extendUnitary h U ψ).ofLp y =
      ∑ a : {i : ι // i ∈ h} → F,
        (U (EuclideanSpace.single a (1 : ℂ))).ofLp (fun j ↦ y j.1) *
          ψ.ofLp (fun i ↦ if hi : i ∈ h then a ⟨i, hi⟩ else y i) := by
  let e : {i : ι // i ∈ h} ≃ Fin h.card := Fintype.equivFinOfCardEq (Fintype.card_coe h)
  let eι : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let emb : Fin h.card ↪ Fin (Fintype.card ι) :=
    ⟨fun a ↦ eι (e.symm a).1, fun _ _ hab ↦ e.symm.injective (Subtype.ext (eι.injective hab))⟩
  let reidxH : QuditSpace F {i : ι // i ∈ h} ≃ₗᵢ[ℂ] QuditSpace F (Fin h.card) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.arrowCongr e (Equiv.refl F))
  let reidxι : QuditSpace F ι ≃ₗᵢ[ℂ] QuditSpace F (Fin (Fintype.card ι)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.arrowCongr eι (Equiv.refl F))
  have hstep : (extendUnitary h U ψ).ofLp y =
      (placeUnitary emb ((reidxH.symm.trans U).trans reidxH) (reidxι ψ)).ofLp (y ∘ eι.symm) := by
    unfold extendUnitary
    dsimp only [LinearIsometryEquiv.trans_apply]
    rw [LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.piLpCongrLeft_apply]
    rfl
  rw [hstep, placeUnitary_apply_sum]
  rw [← (Equiv.arrowCongr e (Equiv.refl F)).sum_comp]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hsingle :
      reidxH.symm (EuclideanSpace.single ((Equiv.arrowCongr e (Equiv.refl F)) a) (1 : ℂ)) =
        EuclideanSpace.single a (1 : ℂ) := by
    rw [LinearIsometryEquiv.symm_apply_eq]
    exact (EuclideanSpace.piLpCongrLeft_single (Equiv.arrowCongr e (Equiv.refl F)) a (1 : ℂ)).symm
  have h1 : (((reidxH.symm.trans U).trans reidxH)
      (EuclideanSpace.single ((Equiv.arrowCongr e (Equiv.refl F)) a) (1 : ℂ))).ofLp
        ((y ∘ eι.symm) ∘ emb) =
      (U (EuclideanSpace.single a (1 : ℂ))).ofLp (fun j ↦ y j.1) := by
    simp only [LinearIsometryEquiv.trans_apply, hsingle, reidxH,
      LinearIsometryEquiv.piLpCongrLeft_apply]
    exact congrArg (U (EuclideanSpace.single a (1 : ℂ))).ofLp (by
      ext j
      change y (eι.symm (eι (e.symm (e j)).1)) = y j.1
      simp)
  have h2 : (reidxι ψ).ofLp
      (mergeTuple emb ((Equiv.arrowCongr e (Equiv.refl F)) a) (y ∘ eι.symm)) =
      ψ.ofLp (fun i ↦ if hi : i ∈ h then a ⟨i, hi⟩ else y i) := by
    simp only [reidxι, LinearIsometryEquiv.piLpCongrLeft_apply]
    exact congrArg ψ.ofLp (by
      ext i
      change mergeTuple emb (a ∘ e.symm) (y ∘ eι.symm) (eι i) = _
      by_cases hi : i ∈ h
      · have heq : eι i = emb (e ⟨i, hi⟩) := by
          change eι i = eι (e.symm (e ⟨i, hi⟩)).1
          simp
        simp only [heq, mergeTuple_apply_emb, hi, ↓reduceDIte, Function.comp_apply,
          Equiv.symm_apply_apply]
      · have hnot : eι i ∉ Finset.univ.image emb := by
          intro hmem
          obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hmem
          have : (e.symm k).1 = i := eι.injective hk
          exact hi (this ▸ (e.symm k).2)
        simp only [mergeTuple_apply_not_mem emb _ _ hnot, hi, ↓reduceDIte, Function.comp_apply,
          Equiv.symm_apply_apply])
  rw [h1, h2]

end ExtendUnitary

section SplitAddressability

variable {F mX mZ ι : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι]
  [Fintype mX] [Fintype mZ]

private lemma extendUnitary_action_on_prod {Q : CSSCode F mX mZ ι} {h : Finset ι}
    (hs : CSSCodeSplitsOn Q h)
    (B₁ : CSSLogicalBasis (restrictCSSCode Q h hs))
    (B₂ : CSSLogicalBasis (restrictCSSCode Q hᶜ hs.compl))
    (G₁ : UnitaryOp F {i : ι // i ∈ h})
    (U₁ : UnitaryOp F (Fin (restrictCSSCode Q h hs).logicalDim))
    (c : ℂ) (_hc : ‖c‖ = 1)
    (hG₁ : ∀ ψ, G₁ (B₁.encode ψ : QuditSpace F {i : ι // i ∈ h}) =
      c • (B₁.encode (U₁ ψ) : QuditSpace F {i : ι // i ∈ h})) :
    let emb₁ : Fin (restrictCSSCode Q h hs).logicalDim ↪ Fin Q.logicalDim :=
      ⟨fun i ↦ (finCongr (logicalDim_split Q h hs).symm) (finSumFinEquiv (.inl i)),
       fun _ _ hab ↦ Sum.inl.inj (finSumFinEquiv.injective ((finCongr _).injective hab))⟩
    IsLogicalOp (cssCodespace Q) (extendUnitary h G₁) ∧
    ∀ ψ : QuditSpace F (Fin Q.logicalDim),
      extendUnitary h G₁ ((prodLogicalBasis hs B₁ B₂).encode ψ : QuditSpace F ι) =
        c • ((prodLogicalBasis hs B₁ B₂).encode (placeUnitary emb₁ U₁ ψ) : QuditSpace F ι) := by
  classical
  let Q₁ := restrictCSSCode Q h hs
  let Q₂ := restrictCSSCode Q hᶜ hs.compl
  let e : Fin Q.logicalDim ≃ Fin Q₁.logicalDim ⊕ Fin Q₂.logicalDim :=
    (finCongr (logicalDim_split Q h hs)).trans finSumFinEquiv.symm
  let emb₁ : Fin Q₁.logicalDim ↪ Fin Q.logicalDim :=
    ⟨fun i ↦ e.symm (.inl i), fun a b hab ↦ Sum.inl.inj (e.symm.injective hab)⟩
  have hsqrt :
      ((Real.sqrt (Nat.card Q.xStabilizer) : ℝ) : ℂ)⁻¹ =
        ((Real.sqrt (Nat.card Q₁.xStabilizer) : ℝ) : ℂ)⁻¹ *
        ((Real.sqrt (Nat.card Q₂.xStabilizer) : ℝ) : ℂ)⁻¹ := by
    have hcard : Nat.card Q.xStabilizer = Nat.card Q₁.xStabilizer * Nat.card Q₂.xStabilizer := by
      have hfin := finrank_split_linearCode hs.1
        (mem_restrictCSSCode_xStabilizer_iff Q h hs)
        (mem_restrictCSSCode_xStabilizer_iff Q hᶜ hs.compl)
      rw [Module.natCard_eq_pow_finrank (K := F) (V := Q.xStabilizer),
        Module.natCard_eq_pow_finrank (K := F) (V := Q₁.xStabilizer),
        Module.natCard_eq_pow_finrank (K := F) (V := Q₂.xStabilizer), hfin, pow_add]
    rw [hcard, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul, mul_inv]
  have hcoset_prod : ∀ (v : Fin Q.logicalDim → F) (y : ι → F),
      (cssCosetVector Q.xStabilizer ((prodLogicalBasis hs B₁ B₂).xComb v)).ofLp y =
        (cssCosetVector Q₁.xStabilizer (B₁.xComb (v ∘ emb₁))).ofLp (fun j ↦ y j.1) *
        (cssCosetVector Q₂.xStabilizer
          (B₂.xComb (fun j ↦ v (e.symm (.inr j))))).ofLp (fun j ↦ y j.1) := by
    intro v y
    have hxcomb : (prodLogicalBasis hs B₁ B₂).xComb v =
        extendByZero h (B₁.xComb (v ∘ emb₁)) +
        extendByZero hᶜ (B₂.xComb (fun j ↦ v (e.symm (.inr j)))) := by
      ext i
      simp only [CSSLogicalBasis.xComb_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.add_apply]
      rw [← e.symm.sum_comp, Fintype.sum_sum_type]
      have h1 : ∀ a : Fin Q₁.logicalDim,
          v (e.symm (.inl a)) * (prodLogicalBasis hs B₁ B₂).xLog (e.symm (.inl a)) i =
            v (emb₁ a) * extendByZero h (B₁.xLog a) i := fun a ↦ by
        rw [prodLogicalBasis_xLog_inl hs B₁ B₂ a]
        rfl
      have h2 : ∀ b : Fin Q₂.logicalDim,
          v (e.symm (.inr b)) * (prodLogicalBasis hs B₁ B₂).xLog (e.symm (.inr b)) i =
            v (e.symm (.inr b)) * extendByZero hᶜ (B₂.xLog b) i := fun b ↦ by
        rw [prodLogicalBasis_xLog_inr hs B₁ B₂ b]
      simp_rw [h1, h2]
      by_cases hi : i ∈ h
      · have hni : i ∉ hᶜ := by simpa using hi
        simp only [extendByZero_apply_mem h _ hi, extendByZero_apply_not_mem hᶜ _ hni, mul_zero,
          Finset.sum_const_zero, add_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Function.comp_apply]
        rfl
      · have hci : i ∈ hᶜ := by simpa using hi
        simp only [extendByZero_apply_not_mem h _ hi, extendByZero_apply_mem hᶜ _ hci, mul_zero,
          Finset.sum_const_zero, zero_add, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rfl
    have hmem_iff : y - (prodLogicalBasis hs B₁ B₂).xComb v ∈ Q.xStabilizer ↔
        ((fun j : {i : ι // i ∈ h} ↦ y j.1) - B₁.xComb (v ∘ emb₁) ∈ Q₁.xStabilizer) ∧
        ((fun j : {i : ι // i ∈ hᶜ} ↦ y j.1) -
          B₂.xComb (fun j ↦ v (e.symm (.inr j))) ∈ Q₂.xStabilizer) := by
      rw [mem_restrictCSSCode_xStabilizer_iff, mem_restrictCSSCode_xStabilizer_iff]
      have hres1 : extendByZero h ((fun j : {i : ι // i ∈ h} ↦ y j.1) - B₁.xComb (v ∘ emb₁)) =
          restrictVec h (y - (prodLogicalBasis hs B₁ B₂).xComb v) := by
        ext i; rw [hxcomb]; by_cases hi : i ∈ h
        · have hni : i ∉ hᶜ := by simpa using hi
          simp [hi, hni]
        · simp [hi]
      have hres2 :
          extendByZero hᶜ ((fun j : {i : ι // i ∈ hᶜ} ↦ y j.1) -
            B₂.xComb (fun j ↦ v (e.symm (.inr j)))) =
          restrictVec hᶜ (y - (prodLogicalBasis hs B₁ B₂).xComb v) := by
        ext i; rw [hxcomb]; by_cases hi : i ∈ h
        · have hni : i ∉ hᶜ := by simpa using hi
          simp [hni]
        · have hci : i ∈ hᶜ := by simpa using hi
          simp [hi, hci]
      rw [hres1, hres2]
      refine ⟨fun hmem ↦ ⟨hs.1 _ hmem, hs.1.compl _ hmem⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
      rw [← restrictVec_add_compl h (y - (prodLogicalBasis hs B₁ B₂).xComb v)]
      exact Q.xStabilizer.add_mem h1 h2
    by_cases h1 : (fun j : {i : ι // i ∈ h} ↦ y j.1) - B₁.xComb (v ∘ emb₁) ∈ Q₁.xStabilizer
    · by_cases h2 : (fun j : {i : ι // i ∈ hᶜ} ↦ y j.1) -
          B₂.xComb (fun j ↦ v (e.symm (.inr j))) ∈ Q₂.xStabilizer
      · rw [cssCosetVector_apply_of_mem (hmem_iff.mpr ⟨h1, h2⟩),
          cssCosetVector_apply_of_mem h1, cssCosetVector_apply_of_mem h2, hsqrt]
      · rw [cssCosetVector_apply_of_notMem (fun hm ↦ h2 (hmem_iff.mp hm).2),
          cssCosetVector_apply_of_notMem h2, mul_zero]
    · rw [cssCosetVector_apply_of_notMem (fun hm ↦ h1 (hmem_iff.mp hm).1),
        cssCosetVector_apply_of_notMem h1, zero_mul]
  have hbasis : ∀ v : Fin Q.logicalDim → F,
      extendUnitary h G₁
        ((prodLogicalBasis hs B₁ B₂).encode (EuclideanSpace.single v (1 : ℂ)) : QuditSpace F ι) =
      c • ((prodLogicalBasis hs B₁ B₂).encode
        (placeUnitary emb₁ U₁ (EuclideanSpace.single v (1 : ℂ))) : QuditSpace F ι) := by
    intro v
    ext y
    rw [extendUnitary_apply_sum, (prodLogicalBasis hs B₁ B₂).encode_single]
    have hlhs :
        ∑ a : {i : ι // i ∈ h} → F,
          (G₁ (EuclideanSpace.single a (1 : ℂ))).ofLp (fun j ↦ y j.1) *
            (cssCosetVector Q.xStabilizer ((prodLogicalBasis hs B₁ B₂).xComb v)).ofLp
              (fun i ↦ if hi : i ∈ h then a ⟨i, hi⟩ else y i) =
        (G₁ (cssCosetVector Q₁.xStabilizer (B₁.xComb (v ∘ emb₁)))).ofLp (fun j ↦ y j.1) *
          (cssCosetVector Q₂.xStabilizer
            (B₂.xComb (fun j ↦ v (e.symm (.inr j))))).ofLp (fun j ↦ y j.1) := by
      have hterm : ∀ a : {i : ι // i ∈ h} → F,
          (cssCosetVector Q.xStabilizer ((prodLogicalBasis hs B₁ B₂).xComb v)).ofLp
            (fun i ↦ if hi : i ∈ h then a ⟨i, hi⟩ else y i) =
          (cssCosetVector Q₁.xStabilizer (B₁.xComb (v ∘ emb₁))).ofLp a *
          (cssCosetVector Q₂.xStabilizer
            (B₂.xComb (fun j ↦ v (e.symm (.inr j))))).ofLp (fun j ↦ y j.1) := by
        intro a
        rw [hcoset_prod]
        exact congrArg₂ (· * ·)
          (congrArg (cssCosetVector Q₁.xStabilizer (B₁.xComb (v ∘ emb₁))).ofLp
            (by ext j; simp [j.2]))
          (congrArg (cssCosetVector Q₂.xStabilizer
              (B₂.xComb (fun j ↦ v (e.symm (.inr j))))).ofLp
            (by ext j; have hnj : j.1 ∉ h := Finset.mem_compl.mp j.2; simp [hnj]))
      simp_rw [hterm, ← mul_assoc, ← Finset.sum_mul]
      congr 1
      have hdec : cssCosetVector Q₁.xStabilizer (B₁.xComb (v ∘ emb₁)) =
          ∑ a : {i : ι // i ∈ h} → F,
            (cssCosetVector Q₁.xStabilizer (B₁.xComb (v ∘ emb₁))).ofLp a •
              EuclideanSpace.single a (1 : ℂ) := by
        ext b
        have hs := map_sum (EuclideanSpace.projₗ b : QuditSpace F {i : ι // i ∈ h} →ₗ[ℂ] ℂ)
          (fun a ↦ (cssCosetVector Q₁.xStabilizer (B₁.xComb (v ∘ emb₁))).ofLp a •
            EuclideanSpace.single a (1 : ℂ)) Finset.univ
        change _ = (EuclideanSpace.projₗ b) _
        rw [hs]; simp [EuclideanSpace.projₗ]
      conv_rhs => rw [hdec, map_sum]
      have hs := map_sum (EuclideanSpace.projₗ (fun j : {i : ι // i ∈ h} ↦ y j.1) :
          QuditSpace F {i : ι // i ∈ h} →ₗ[ℂ] ℂ)
        (fun a ↦ G₁ ((cssCosetVector Q₁.xStabilizer (B₁.xComb (v ∘ emb₁))).ofLp a •
          EuclideanSpace.single a (1 : ℂ))) Finset.univ
      change _ = (EuclideanSpace.projₗ (fun j : {i : ι // i ∈ h} ↦ y j.1)) _
      rw [hs]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp [EuclideanSpace.projₗ, map_smul, mul_comm]
    rw [hlhs, ← B₁.encode_single, hG₁]
    simp only [PiLp.smul_apply, smul_eq_mul, mul_assoc]
    congr 1
    have hU₁ : U₁ (EuclideanSpace.single (v ∘ emb₁) (1 : ℂ)) =
        ∑ w₁ : Fin Q₁.logicalDim → F,
          (U₁ (EuclideanSpace.single (v ∘ emb₁) (1 : ℂ))).ofLp w₁ •
            EuclideanSpace.single w₁ (1 : ℂ) := by
      ext w₁
      have hs := map_sum (EuclideanSpace.projₗ w₁ : QuditSpace F (Fin Q₁.logicalDim) →ₗ[ℂ] ℂ)
        (fun a ↦ (U₁ (EuclideanSpace.single (v ∘ emb₁) (1 : ℂ))).ofLp a •
          EuclideanSpace.single a (1 : ℂ)) Finset.univ
      change _ = (EuclideanSpace.projₗ w₁) _
      rw [hs]; simp [EuclideanSpace.projₗ]
    have hplace : placeUnitary emb₁ U₁ (EuclideanSpace.single v (1 : ℂ)) =
        ∑ w₁ : Fin Q₁.logicalDim → F,
          (U₁ (EuclideanSpace.single (v ∘ emb₁) (1 : ℂ))).ofLp w₁ •
            EuclideanSpace.single (mergeTuple emb₁ w₁ v) (1 : ℂ) := by
      ext z
      rw [placeUnitary_apply_sum]
      have hterm : ∀ a : Fin Q₁.logicalDim → F,
          (U₁ (EuclideanSpace.single a (1 : ℂ))).ofLp (z ∘ emb₁) *
            (EuclideanSpace.single v (1 : ℂ)).ofLp (mergeTuple emb₁ a v) =
          if a = v ∘ emb₁ then
            (U₁ (EuclideanSpace.single (v ∘ emb₁) (1 : ℂ))).ofLp (z ∘ emb₁) else 0 := by
        intro a
        simp only [PiLp.single_apply]
        by_cases ha : a = v ∘ emb₁
        · subst ha; simp
        · have hne : mergeTuple emb₁ a v ≠ v := fun heq ↦ ha (by
            have := congrArg (· ∘ emb₁) heq; simpa using this)
          simp [ha, hne]
      have hsum_lhs :
          ∑ a : Fin Q₁.logicalDim → F,
            (U₁ (EuclideanSpace.single a (1 : ℂ))).ofLp (z ∘ emb₁) *
              (EuclideanSpace.single v (1 : ℂ)).ofLp (mergeTuple emb₁ a z) =
          if ∀ j : Fin Q.logicalDim, j ∉ Finset.univ.image emb₁ → z j = v j then
            (U₁ (EuclideanSpace.single (v ∘ emb₁) (1 : ℂ))).ofLp (z ∘ emb₁)
          else 0 := by
        split_ifs with hout
        · have hmerg : ∀ a, mergeTuple emb₁ a z = mergeTuple emb₁ a v := fun a ↦ by
            ext j
            by_cases hj : j ∈ Finset.univ.image emb₁
            · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hj; simp
            · rw [mergeTuple_apply_not_mem emb₁ a z hj, mergeTuple_apply_not_mem emb₁ a v hj,
                hout j hj]
          simp_rw [hmerg, hterm]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        · refine Finset.sum_eq_zero fun a _ ↦ ?_
          push Not at hout
          obtain ⟨j, hj_not, hj_ne⟩ := hout
          have hne : mergeTuple emb₁ a z ≠ v := fun heq ↦ hj_ne (by
            have := congrFun heq j
            rwa [mergeTuple_apply_not_mem emb₁ a z hj_not] at this)
          simp [hne]
      rw [hsum_lhs]
      have hs := map_sum (EuclideanSpace.projₗ z : QuditSpace F (Fin Q.logicalDim) →ₗ[ℂ] ℂ)
        (fun w₁ ↦ (U₁ (EuclideanSpace.single (v ∘ emb₁) (1 : ℂ))).ofLp w₁ •
          EuclideanSpace.single (mergeTuple emb₁ w₁ v) (1 : ℂ)) Finset.univ
      change _ = (EuclideanSpace.projₗ z) _
      rw [hs]
      simp only [EuclideanSpace.projₗ, LinearMap.map_smul, PiLp.projₗ_apply, PiLp.single_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero]
      split_ifs with hout
      · have heq_iff : ∀ w₁, z = mergeTuple emb₁ w₁ v ↔ w₁ = z ∘ emb₁ := fun w₁ ↦ by
          constructor
          · intro hz; rw [hz]; simp
          · intro hw; subst hw; ext j
            by_cases hj : j ∈ Finset.univ.image emb₁
            · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hj; simp
            · rw [mergeTuple_apply_not_mem emb₁ _ v hj, hout j hj]
        simp_rw [heq_iff]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · symm
        refine Finset.sum_eq_zero fun w₁ _ ↦ ?_
        push Not at hout
        obtain ⟨j, hj_not, hj_ne⟩ := hout
        have hne : z ≠ mergeTuple emb₁ w₁ v := fun heq ↦ hj_ne (by
          have := congrFun heq j
          rwa [mergeTuple_apply_not_mem emb₁ w₁ v hj_not] at this)
        simp [hne]
    rw [hplace, map_sum, Submodule.coe_sum]
    conv_lhs => rw [hU₁, map_sum, Submodule.coe_sum]
    have hs1 := map_sum (EuclideanSpace.projₗ (fun j : {i : ι // i ∈ h} ↦ y j.1) :
        QuditSpace F {i : ι // i ∈ h} →ₗ[ℂ] ℂ)
      (fun w₁ ↦ ((B₁.encode ((U₁ (EuclideanSpace.single (v ∘ emb₁) (1 : ℂ))).ofLp w₁ •
        EuclideanSpace.single w₁ (1 : ℂ))) : QuditSpace F {i : ι // i ∈ h})) Finset.univ
    have hs2 := map_sum (EuclideanSpace.projₗ y : QuditSpace F ι →ₗ[ℂ] ℂ)
      (fun w₁ ↦ (((prodLogicalBasis hs B₁ B₂).encode
        ((U₁ (EuclideanSpace.single (v ∘ emb₁) (1 : ℂ))).ofLp w₁ •
          EuclideanSpace.single (mergeTuple emb₁ w₁ v) (1 : ℂ))) : QuditSpace F ι)) Finset.univ
    change (EuclideanSpace.projₗ _ _) * _ = (EuclideanSpace.projₗ y _)
    rw [hs1, hs2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w₁ _ ↦ ?_
    simp only [map_smul, Submodule.coe_smul_of_tower, EuclideanSpace.projₗ, PiLp.projₗ_apply,
      smul_eq_mul, B₁.encode_single, (prodLogicalBasis hs B₁ B₂).encode_single, hcoset_prod,
      mul_assoc]
    have hcomp1 : mergeTuple emb₁ w₁ v ∘ emb₁ = w₁ := mergeTuple_comp_emb emb₁ w₁ v
    have hcomp2 : (fun j : Fin Q₂.logicalDim ↦ mergeTuple emb₁ w₁ v (e.symm (.inr j))) =
        fun j : Fin Q₂.logicalDim ↦ v (e.symm (.inr j)) := by
      ext j
      have hnot : e.symm (.inr j) ∉ Finset.univ.image emb₁ := by
        intro hmem; obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hmem
        exact Sum.inl_ne_inr (e.symm.injective ha)
      exact mergeTuple_apply_not_mem emb₁ w₁ v hnot
    rw [hcomp1, hcomp2]
  have hact : ∀ ψ : QuditSpace F (Fin Q.logicalDim),
      extendUnitary h G₁ ((prodLogicalBasis hs B₁ B₂).encode ψ : QuditSpace F ι) =
        c • ((prodLogicalBasis hs B₁ B₂).encode (placeUnitary emb₁ U₁ ψ) : QuditSpace F ι) := by
    intro ψ
    have hψ : ψ = ∑ v : Fin Q.logicalDim → F, ψ.ofLp v • EuclideanSpace.single v (1 : ℂ) := by
      ext v
      have hs := map_sum (EuclideanSpace.projₗ v : QuditSpace F (Fin Q.logicalDim) →ₗ[ℂ] ℂ)
        (fun x ↦ ψ.ofLp x • EuclideanSpace.single x (1 : ℂ)) Finset.univ
      change _ = (EuclideanSpace.projₗ v) _
      rw [hs]; simp [EuclideanSpace.projₗ]
    conv_lhs => rw [hψ]
    conv_rhs => rw [hψ]
    simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.smul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [hbasis v, smul_comm]
  refine ⟨fun φ hφ ↦ ?_, hact⟩
  let ψ := (prodLogicalBasis hs B₁ B₂).encode.symm ⟨φ, hφ⟩
  have hφ_eq : φ = ((prodLogicalBasis hs B₁ B₂).encode ψ : QuditSpace F ι) := by
    simp [ψ]
  rw [hφ_eq, hact ψ]
  exact (cssCodespace Q).smul_mem c ((prodLogicalBasis hs B₁ B₂).encode (placeUnitary emb₁ U₁ ψ)).2

/-- **Proposition `prop:split-code-params`, bullet 3 (single-qubit addressability)**
(`main.tex:448-457`): if a single-qudit gate `U` (`p = 1`) is `P₁`-addressable on `Q₁ = Q|_h` and
`P₂`-addressable on `Q₂ = Q|_hᶜ`, and `P` contains extensions of `P₁` and `P₂` by identity on the
complementary block, then `U` is `P`-addressable on `Q` (in the product logical basis). -/
theorem split_single_qubit_addressable {Q : CSSCode F mX mZ ι} {h : Finset ι}
    (hs : CSSCodeSplitsOn Q h)
    (B₁ : CSSLogicalBasis (restrictCSSCode Q h hs))
    (B₂ : CSSLogicalBasis (restrictCSSCode Q hᶜ hs.compl))
    {P₁ : Set (UnitaryOp F {i : ι // i ∈ h})}
    {P₂ : Set (UnitaryOp F {i : ι // i ∈ hᶜ})}
    {P : Set (UnitaryOp F ι)}
    (hP₁ : ∀ G ∈ P₁, extendUnitary h G ∈ P)
    (hP₂ : ∀ G ∈ P₂, extendUnitary hᶜ G ∈ P)
    (U : UnitaryOp F (Fin 1))
    (haddr₁ : IsAddressable B₁ P₁ U) (haddr₂ : IsAddressable B₂ P₂ U) :
    IsAddressable (prodLogicalBasis hs B₁ B₂) P U := by
  classical
  let Q₁ := restrictCSSCode Q h hs
  let Q₂ := restrictCSSCode Q hᶜ hs.compl
  have hk : Q₁.logicalDim + Q₂.logicalDim = Q.logicalDim := (logicalDim_split Q h hs).symm
  let e : Fin Q.logicalDim ≃ Fin Q₁.logicalDim ⊕ Fin Q₂.logicalDim :=
    (finCongr hk.symm).trans finSumFinEquiv.symm
  intro t
  cases ht : e (t 0) with
  | inl i₁ =>
    let t₁ : Fin 1 ↪ Fin Q₁.logicalDim := ⟨fun _ ↦ i₁, fun a b _ ↦ Subsingleton.elim a b⟩
    obtain ⟨G₁, hG₁P, hG₁⟩ := haddr₁ t₁
    have hact := extendUnitary_action_on_prod hs B₁ B₂ G₁ (placeUnitary t₁ U) 1 norm_one
      (fun ψ ↦ by simpa using hG₁.2 ψ)
    refine ⟨extendUnitary h G₁, hP₁ G₁ hG₁P, hact.1, fun ψ ↦ ?_⟩
    have h1 := hact.2 ψ
    rw [one_smul] at h1
    rw [h1]
    congr 2
    let emb₁ : Fin Q₁.logicalDim ↪ Fin Q.logicalDim :=
      ⟨fun i ↦ (finCongr (logicalDim_split Q h hs).symm) (finSumFinEquiv (.inl i)),
       fun a b hab ↦ Sum.inl.inj (finSumFinEquiv.injective ((finCongr _).injective hab))⟩
    have ht_eq : t = t₁.trans emb₁ := by
      refine Function.Embedding.ext fun j ↦ ?_
      have hj : j = 0 := Subsingleton.elim j 0; subst hj
      change t 0 = e.symm (.inl i₁)
      rw [← ht, e.symm_apply_apply]
    rw [ht_eq, placeUnitary_trans t₁ emb₁ U]
  | inr i₂ =>
    let t₂ : Fin 1 ↪ Fin Q₂.logicalDim := ⟨fun _ ↦ i₂, fun a b _ ↦ Subsingleton.elim a b⟩
    obtain ⟨G₂, hG₂P, hG₂⟩ := haddr₂ t₂
    let Q₁' := restrictCSSCode Q hᶜᶜ hs.compl.compl
    have hk' : Q₂.logicalDim + Q₁'.logicalDim = Q.logicalDim :=
      (logicalDim_split Q hᶜ hs.compl).symm
    have hdim_cc : Q₁'.logicalDim = Q₁.logicalDim := by omega
    let e_cc : {i : ι // i ∈ hᶜᶜ} ≃ {i : ι // i ∈ h} :=
      { toFun := fun x ↦ ⟨x.1, by
          let j := x.1
          have hj : j ∈ hᶜᶜ := x.2
          rwa [compl_compl] at hj⟩
        invFun := fun y ↦ ⟨y.1, by rw [compl_compl]; exact y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hext_cc : ∀ (v : {i : ι // i ∈ h} → F),
        extendByZero hᶜᶜ (v ∘ e_cc) = extendByZero h v := fun v ↦ by
      ext i
      by_cases hi : i ∈ h
      · simp [hi, e_cc]
      · simp [hi]
    let B₁' : CSSLogicalBasis Q₁' :=
      { xLog := fun i ↦ B₁.xLog (finCongr hdim_cc i) ∘ e_cc
        zLog := fun j ↦ B₁.zLog (finCongr hdim_cc j) ∘ e_cc
        xLog_mem := fun i ↦ by
          rw [mem_restrictCSSCode_zCode_iff, hext_cc]
          exact (mem_restrictCSSCode_zCode_iff Q h hs _).mp (B₁.xLog_mem _)
        zLog_mem := fun j ↦ by
          rw [mem_restrictCSSCode_xCode_iff, hext_cc]
          exact (mem_restrictCSSCode_xCode_iff Q h hs _).mp (B₁.zLog_mem _)
        dot_xLog_zLog := fun i j ↦ by
          have hdot : (B₁.xLog (finCongr hdim_cc i) ∘ e_cc) ⬝ᵥ
              (B₁.zLog (finCongr hdim_cc j) ∘ e_cc) =
              B₁.xLog (finCongr hdim_cc i) ⬝ᵥ B₁.zLog (finCongr hdim_cc j) := by
            simp only [dotProduct, Function.comp_apply]
            exact e_cc.sum_comp (fun x ↦ B₁.xLog (finCongr hdim_cc i) x *
              B₁.zLog (finCongr hdim_cc j) x)
          rw [hdot, B₁.dot_xLog_zLog]
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij] }
    have hact := extendUnitary_action_on_prod hs.compl B₂ B₁' G₂ (placeUnitary t₂ U) 1 norm_one
      (fun ψ ↦ by simpa using hG₂.2 ψ)
    let e' : Fin Q.logicalDim ≃ Fin Q₂.logicalDim ⊕ Fin Q₁'.logicalDim :=
      (finCongr (logicalDim_split Q hᶜ hs.compl)).trans finSumFinEquiv.symm
    let eQ₁ : Fin Q₁.logicalDim ≃ Fin Q₁'.logicalDim := (finCongr hdim_cc).symm
    let eSwap : Fin Q.logicalDim ≃ Fin Q.logicalDim :=
      e.trans (((Equiv.sumCongr eQ₁ (Equiv.refl _)).trans (Equiv.sumComm _ _)).trans e'.symm)
    have hB_swap : ∀ (v : Fin Q.logicalDim → F),
        (prodLogicalBasis hs B₁ B₂).xComb v =
          (prodLogicalBasis hs.compl B₂ B₁').xComb (v ∘ eSwap.symm) := by
      intro v; ext i
      simp only [CSSLogicalBasis.xComb_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← eSwap.symm.sum_comp]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Function.comp_apply]
      congr 1
      cases hj : e (eSwap.symm j) with
      | inl j₁ =>
        have h1 : eSwap.symm j =
            ((finCongr (logicalDim_split Q h hs)).trans finSumFinEquiv.symm).symm (.inl j₁) :=
          e.injective (hj.trans (Equiv.apply_symm_apply _ _).symm)
        have h2 : j =
            ((finCongr (logicalDim_split Q hᶜ hs.compl)).trans finSumFinEquiv.symm).symm
              (.inr (eQ₁ j₁)) := by
          apply e'.injective
          calc e' j = e' (eSwap (eSwap.symm j)) := by rw [eSwap.apply_symm_apply]
            _ = Sum.inr (eQ₁ j₁) := by
              change e' (e'.symm (Equiv.sumComm _ _ (Equiv.sumCongr eQ₁ (Equiv.refl _)
                (e (eSwap.symm j))))) = _
              rw [hj, e'.apply_symm_apply]; rfl
            _ = _ := by rw [Equiv.apply_symm_apply]
        rw [h1, prodLogicalBasis_xLog_inl hs B₁ B₂ j₁, h2,
          prodLogicalBasis_xLog_inr hs.compl B₂ B₁' (eQ₁ j₁)]
        have h3 := congrFun (hext_cc (B₁.xLog (finCongr hdim_cc (eQ₁ j₁)))) i
        have h4 : finCongr hdim_cc (eQ₁ j₁) = j₁ := by simp [eQ₁]
        rw [h4] at h3
        exact h3.symm
      | inr j₂ =>
        have h1 : eSwap.symm j =
            ((finCongr (logicalDim_split Q h hs)).trans finSumFinEquiv.symm).symm (.inr j₂) :=
          e.injective (hj.trans (Equiv.apply_symm_apply _ _).symm)
        have h2 : j =
            ((finCongr (logicalDim_split Q hᶜ hs.compl)).trans finSumFinEquiv.symm).symm
              (.inl j₂) := by
          apply e'.injective
          calc e' j = e' (eSwap (eSwap.symm j)) := by rw [eSwap.apply_symm_apply]
            _ = Sum.inl j₂ := by
              change e' (e'.symm (Equiv.sumComm _ _ (Equiv.sumCongr eQ₁ (Equiv.refl _)
                (e (eSwap.symm j))))) = _
              rw [hj, e'.apply_symm_apply]; rfl
            _ = _ := by rw [Equiv.apply_symm_apply]
        rw [h1, prodLogicalBasis_xLog_inr hs B₁ B₂ j₂, h2,
          prodLogicalBasis_xLog_inl hs.compl B₂ B₁' j₂]
    have hreidx : ∀ ψ : QuditSpace F (Fin Q.logicalDim),
        ((prodLogicalBasis hs B₁ B₂).encode ψ : QuditSpace F ι) =
          ((prodLogicalBasis hs.compl B₂ B₁').encode
            (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
              (Equiv.arrowCongr eSwap (Equiv.refl F)) ψ) : QuditSpace F ι) := by
      intro ψ
      have hψ : ψ = ∑ v : Fin Q.logicalDim → F, ψ.ofLp v • EuclideanSpace.single v (1 : ℂ) := by
        ext v
        have hsum := map_sum (EuclideanSpace.projₗ v : QuditSpace F (Fin Q.logicalDim) →ₗ[ℂ] ℂ)
          (fun x ↦ ψ.ofLp x • EuclideanSpace.single x (1 : ℂ)) Finset.univ
        change _ = (EuclideanSpace.projₗ v) _
        rw [hsum]; simp [EuclideanSpace.projₗ]
      conv_lhs => rw [hψ]
      conv_rhs => rw [hψ]
      simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul_of_tower]
      refine Finset.sum_congr rfl fun v _ ↦ congrArg (ψ.ofLp v • ·) ?_
      have hsng : LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
          (Equiv.arrowCongr eSwap (Equiv.refl F)) (EuclideanSpace.single v (1 : ℂ)) =
          EuclideanSpace.single (v ∘ eSwap.symm) (1 : ℂ) := by
        ext w
        change (EuclideanSpace.single v (1 : ℂ)).ofLp (w ∘ eSwap) =
          (EuclideanSpace.single (v ∘ eSwap.symm) (1 : ℂ)).ofLp w
        simp only [PiLp.single_apply]
        have hiff : w ∘ eSwap = v ↔ w = v ∘ eSwap.symm :=
          ⟨fun h ↦ by ext x; have := congrFun h (eSwap.symm x); simpa using this,
           fun h ↦ by subst h; ext x; simp⟩
        exact ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)
      rw [hsng, CSSLogicalBasis.encode_single, CSSLogicalBasis.encode_single, hB_swap v]
    refine ⟨extendUnitary hᶜ G₂, hP₂ G₂ hG₂P, hact.1, fun ψ ↦ ?_⟩
    rw [hreidx ψ, hact.2, one_smul, hreidx (placeUnitary t U ψ)]
    congr 2
    let emb₂ : Fin Q₂.logicalDim ↪ Fin Q.logicalDim :=
      ⟨fun i ↦ (finCongr (logicalDim_split Q hᶜ hs.compl).symm) (finSumFinEquiv (.inl i)),
       fun a b hab ↦ Sum.inl.inj (finSumFinEquiv.injective ((finCongr _).injective hab))⟩
    rw [placeUnitary_trans t₂ emb₂ U]
    have ht_swap : t₂.trans emb₂ = t.trans eSwap.toEmbedding := by
      refine Function.Embedding.ext fun j ↦ ?_
      have hj : j = 0 := Subsingleton.elim j 0; subst hj
      change (finCongr hk') (finSumFinEquiv (.inl i₂)) = eSwap (t 0)
      simp only [eSwap, Equiv.trans_apply, ht, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply,
        Equiv.sumComm_apply, Sum.swap_inr, e', Equiv.symm_trans_apply, Equiv.symm_symm,
        finCongr_symm]
    rw [ht_swap]
    ext z
    change (placeUnitary (t.trans eSwap.toEmbedding) U
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
        (Equiv.arrowCongr eSwap (Equiv.refl F)) ψ)).ofLp z =
      (placeUnitary t U ψ).ofLp (z ∘ eSwap)
    rw [placeUnitary_apply_sum, placeUnitary_apply_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    exact congrArg ψ.ofLp (by
      ext j
      by_cases hj : j ∈ Finset.univ.image t
      · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hj
        change mergeTuple (t.trans eSwap.toEmbedding) a z ((t.trans eSwap.toEmbedding) x) = _
        rw [mergeTuple_apply_emb, mergeTuple_apply_emb]
      · have hnot : eSwap j ∉ Finset.univ.image (t.trans eSwap.toEmbedding) := by
          intro hm; obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hm
          exact hj (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, eSwap.injective hx⟩)
        change mergeTuple (t.trans eSwap.toEmbedding) a z (eSwap j) = _
        rw [mergeTuple_apply_not_mem _ a z hnot, mergeTuple_apply_not_mem t a (z ∘ eSwap) hj]
        rfl)

/-- **Proposition `prop:split-code-params`, bullet 3 (partial addressability, left block)**
(`main.tex:448-457`): if a `p`-qudit gate `U` is `P₁`-partially addressable on `Q₁ = Q|_h` and `P`
contains extensions of `P₁` by identity on `hᶜ`, then `U` is `P`-partially addressable on `Q`. -/
theorem split_partial_addressable_left {Q : CSSCode F mX mZ ι} {h : Finset ι}
    (hs : CSSCodeSplitsOn Q h)
    (B₁ : CSSLogicalBasis (restrictCSSCode Q h hs))
    (B₂ : CSSLogicalBasis (restrictCSSCode Q hᶜ hs.compl))
    {P₁ : Set (UnitaryOp F {i : ι // i ∈ h})}
    {P : Set (UnitaryOp F ι)}
    (hP₁ : ∀ G ∈ P₁, extendUnitary h G ∈ P)
    {p : ℕ} (U : UnitaryOp F (Fin p))
    (hpart₁ : IsPartialAddressable B₁ P₁ U) :
    IsPartialAddressable (prodLogicalBasis hs B₁ B₂) P U := by
  let Q₁ := restrictCSSCode Q h hs
  let emb₁ : Fin Q₁.logicalDim ↪ Fin Q.logicalDim :=
    ⟨fun i ↦ (finCongr (logicalDim_split Q h hs).symm) (finSumFinEquiv (.inl i)),
     fun a b hab ↦ Sum.inl.inj (finSumFinEquiv.injective ((finCongr _).injective hab))⟩
  obtain ⟨I₁, hne₁, hdisj₁, ⟨j₀, hj₀⟩, G₁, hG₁P, hG₁L, c, hc, hG₁act⟩ := hpart₁
  let mapEmb : (Fin p ↪ Fin Q₁.logicalDim) ↪ (Fin p ↪ Fin Q.logicalDim) :=
    ⟨fun t ↦ t.trans emb₁, fun t₁ t₂ ht ↦
      Function.Embedding.ext fun a ↦ emb₁.injective (congrFun (congrArg DFunLike.coe ht) a)⟩
  let I : Finset (Fin p ↪ Fin Q.logicalDim) := I₁.map mapEmb
  have hne : I.Nonempty := hne₁.map
  have hdisj : PairwiseDisjointTuples I := by
    intro t₁ ht₁ t₂ ht₂ hne'
    obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_map.mp ht₁
    obtain ⟨s₂, hs₂, rfl⟩ := Finset.mem_map.mp ht₂
    have hsne : s₁ ≠ s₂ := fun heq ↦ hne' (by rw [heq])
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨a₁, -, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨a₂, -, ha₂⟩ := Finset.mem_image.mp hx₂
    have heq : s₂ a₂ = s₁ a₁ := emb₁.injective ha₂
    exact Finset.disjoint_left.mp (hdisj₁ s₁ hs₁ s₂ hs₂ hsne)
      (Finset.mem_image_of_mem s₁ (Finset.mem_univ a₁))
      (heq ▸ Finset.mem_image_of_mem s₂ (Finset.mem_univ a₂))
  have hj₀' : emb₁ j₀ ∉ coveredQudits I := by
    intro hmem
    obtain ⟨t, ht, hx⟩ := Finset.mem_biUnion.mp hmem
    obtain ⟨s, hsI, rfl⟩ := Finset.mem_map.mp ht
    obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hx
    have : s a = j₀ := emb₁.injective ha
    exact hj₀ (Finset.mem_biUnion.mpr
      ⟨s, hsI, this ▸ Finset.mem_image_of_mem s (Finset.mem_univ a)⟩)
  have hact := extendUnitary_action_on_prod hs B₁ B₂ G₁ (placeDisjointTuples I₁ U) c hc hG₁act
  refine ⟨I, hne, hdisj, ⟨emb₁ j₀, hj₀'⟩, extendUnitary h G₁, hP₁ G₁ hG₁P, hact.1, c, hc, ?_⟩
  have hplace_eq : placeUnitary emb₁ (placeDisjointTuples I₁ U) = placeDisjointTuples I U := by
    have hlist : (I₁.toList.map mapEmb).Nodup := I₁.nodup_toList.map mapEmb.injective
    have hset : ∀ t, t ∈ I₁.toList.map mapEmb ↔ t ∈ I := fun t ↦ by simp [I]
    rw [placeDisjointTuples_eq_prodUnitary hdisj U hlist hset, List.map_map,
      placeDisjointTuples_eq_prodUnitary hdisj₁ U I₁.nodup_toList (by simp)]
    induction I₁.toList with
    | nil =>
      simp only [List.map_nil, prodUnitary_nil]
      exact placeUnitary_refl (F := F) emb₁
    | cons s ss ih =>
      simp only [List.map_cons, prodUnitary_cons, placeUnitary_comp, Function.comp_apply, ih]
      exact congrArg (fun X ↦ compUnitary X _) (placeUnitary_trans s emb₁ U)
  intro ψ
  rw [hact.2 ψ, hplace_eq]

end SplitAddressability

/-- **Counterexample to Proposition `prop:split-code-params` bullet 3 for `p = 2` gates**
(`main.tex:455`): no product unitary `U₁ ⊗ U₂` acting separately on the two blocks of a split
`4`-qubit space (`{0, 1}` and `{2, 3}`) can implement a logical `CNOT` across the split (control
on qubit `0`, target on qubit `2`), even though `CNOT` is addressable on each `2`-qubit block
individually. -/
theorem counterexample_split_two_qubit_not_addressable :
    let cnotCross : UnitaryOp (ZMod 2) (Fin 4) :=
      { toLinearEquiv :=
          { toFun := fun (ψ : QuditSpace (ZMod 2) (Fin 4)) ↦
              WithLp.toLp 2 (fun x : Fin 4 → ZMod 2 ↦
                ψ.ofLp (Function.update x 2 (x 2 + x 0)))
            invFun := fun (ψ : QuditSpace (ZMod 2) (Fin 4)) ↦
              WithLp.toLp 2 (fun x : Fin 4 → ZMod 2 ↦
                ψ.ofLp (Function.update x 2 (x 2 + x 0)))
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl
            left_inv := fun (ψ : QuditSpace (ZMod 2) (Fin 4)) ↦ by
              ext x; change ψ.ofLp _ = ψ.ofLp x
              exact congrArg ψ.ofLp (by
                ext i; fin_cases i <;>
                  simp only [Fin.isValue, Function.update_self, ne_eq, Fin.reduceEq,
                    not_false_eq_true, Function.update_of_ne, Fin.reduceFinMk]
                rw [add_assoc, CharTwo.add_self_eq_zero, add_zero])
            right_inv := fun (ψ : QuditSpace (ZMod 2) (Fin 4)) ↦ by
              ext x; change ψ.ofLp _ = ψ.ofLp x
              exact congrArg ψ.ofLp (by
                ext i; fin_cases i <;>
                  simp only [Fin.isValue, Function.update_self, ne_eq, Fin.reduceEq,
                    not_false_eq_true, Function.update_of_ne, Fin.reduceFinMk]
                rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]) }
        norm_map' := fun (ψ : QuditSpace (ZMod 2) (Fin 4)) ↦ by
          change ‖(WithLp.toLp 2 (fun x : Fin 4 → ZMod 2 ↦
            ψ.ofLp (Function.update x 2 (x 2 + x 0))) : QuditSpace (ZMod 2) (Fin 4))‖ = ‖ψ‖
          have hinv : Function.Involutive
              (fun x : Fin 4 → ZMod 2 ↦ Function.update x 2 (x 2 + x 0)) := fun x ↦ by
            ext i; fin_cases i <;>
              simp only [Fin.isValue, Function.update_self, ne_eq, Fin.reduceEq,
                not_false_eq_true, Function.update_of_ne, Fin.reduceFinMk]
            rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
          have hsq : ‖(WithLp.toLp 2 (fun x : Fin 4 → ZMod 2 ↦
              ψ.ofLp (Function.update x 2 (x 2 + x 0))) : QuditSpace (ZMod 2) (Fin 4))‖ ^ 2 =
              ‖ψ‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
            exact Equiv.sum_comp (hinv.toPerm _) (fun y ↦ ‖ψ.ofLp y‖ ^ 2)
          nlinarith [norm_nonneg (WithLp.toLp 2 (fun x : Fin 4 → ZMod 2 ↦
            ψ.ofLp (Function.update x 2 (x 2 + x 0))) : QuditSpace (ZMod 2) (Fin 4)),
            norm_nonneg ψ] }
    let hLeft : Finset (Fin 4) := {0, 1}
    ∀ (U₁ : UnitaryOp (ZMod 2) {i : Fin 4 // i ∈ hLeft})
      (U₂ : UnitaryOp (ZMod 2) {i : Fin 4 // i ∈ hLeftᶜ}),
      compUnitary (extendUnitary hLeft U₁) (extendUnitary hLeftᶜ U₂) ≠ cnotCross := by
  intro cnotCross hLeft U₁ U₂ heq
  have hcnot : ∀ (ψ : QuditSpace (ZMod 2) (Fin 4)) (y : Fin 4 → ZMod 2),
      (cnotCross ψ).ofLp y = ψ.ofLp (Function.update y 2 (y 2 + y 0)) := fun _ _ ↦ rfl
  let x00 : Fin 4 → ZMod 2 := ![0, 0, 0, 0]
  let x10 : Fin 4 → ZMod 2 := ![1, 0, 0, 0]
  let x11 : Fin 4 → ZMod 2 := ![1, 0, 1, 0]
  have hprod : ∀ (x y : Fin 4 → ZMod 2),
      (compUnitary (extendUnitary hLeft U₁) (extendUnitary hLeftᶜ U₂)
        (EuclideanSpace.single x (1 : ℂ))).ofLp y =
      (U₁ (EuclideanSpace.single (fun j ↦ x j.1) (1 : ℂ))).ofLp (fun j ↦ y j.1) *
      (U₂ (EuclideanSpace.single (fun j ↦ x j.1) (1 : ℂ))).ofLp (fun j ↦ y j.1) := by
    intro x y
    rw [compUnitary_apply, extendUnitary_apply_sum]
    have hinner : ∀ a : {i : Fin 4 // i ∈ hLeft} → ZMod 2,
        (extendUnitary hLeftᶜ U₂ (EuclideanSpace.single x (1 : ℂ))).ofLp
          (fun i ↦ if hi : i ∈ hLeft then a ⟨i, hi⟩ else y i) =
        if a = fun j ↦ x j.1 then
          (U₂ (EuclideanSpace.single (fun j ↦ x j.1) (1 : ℂ))).ofLp (fun j ↦ y j.1)
        else 0 := by
      intro a
      rw [extendUnitary_apply_sum]
      have hterm : ∀ b : {i : Fin 4 // i ∈ hLeftᶜ} → ZMod 2,
          (EuclideanSpace.single x (1 : ℂ)).ofLp
            (fun i ↦ if hi : i ∈ hLeftᶜ then b ⟨i, hi⟩
              else (if hi' : i ∈ hLeft then a ⟨i, hi'⟩ else y i)) =
          if a = (fun j ↦ x j.1) ∧ b = (fun j ↦ x j.1) then 1 else 0 := by
        intro b
        simp only [PiLp.single_apply]
        have hiff : (fun i ↦ if hi : i ∈ hLeftᶜ then b ⟨i, hi⟩
              else if hi' : i ∈ hLeft then a ⟨i, hi'⟩ else y i) = x ↔
            a = (fun j ↦ x j.1) ∧ b = (fun j ↦ x j.1) := by
          constructor
          · intro hfx
            refine ⟨?_, ?_⟩
            · ext ⟨i, hi⟩
              have hni : i ∉ hLeftᶜ := by simpa using hi
              have := congrFun hfx i; simpa [hi, hni] using this
            · ext ⟨i, hi⟩
              have := congrFun hfx i; simpa [hi] using this
          · rintro ⟨rfl, rfl⟩
            ext i
            by_cases hi : i ∈ hLeftᶜ
            · simp [hi]
            · have hi' : i ∈ hLeft := by simpa using hi
              simp [hi, hi']
        exact ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)
      simp_rw [hterm]
      by_cases ha : a = fun j ↦ x j.1
      · subst ha
        simp only [true_and, ↓reduceIte, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ]
        exact congrArg (U₂ (EuclideanSpace.single (fun j ↦ x j.1) (1 : ℂ))).ofLp (by
          ext ⟨i, hi⟩
          have hni : i ∉ hLeft := Finset.mem_compl.mp hi
          simp [hni])
      · simp [ha]
    simp_rw [hinner, mul_ite, mul_zero]
    simp
  have h1 : (U₁ (EuclideanSpace.single (fun j : {i : Fin 4 // i ∈ hLeft} ↦ x00 j.1) (1 : ℂ))).ofLp
        (fun j ↦ x00 j.1) *
      (U₂ (EuclideanSpace.single (fun j : {i : Fin 4 // i ∈ hLeftᶜ} ↦ x00 j.1) (1 : ℂ))).ofLp
        (fun j ↦ x00 j.1) = 1 := by
    have := congrArg (fun W : UnitaryOp (ZMod 2) (Fin 4) ↦
      (W (EuclideanSpace.single x00 (1 : ℂ))).ofLp x00) heq
    rw [hprod, hcnot] at this
    have hupd : Function.update x00 2 (x00 2 + x00 0) = x00 := by
      ext i; fin_cases i <;> decide
    rw [hupd] at this
    simpa [PiLp.single_apply] using this
  have h2 : (U₁ (EuclideanSpace.single (fun j : {i : Fin 4 // i ∈ hLeft} ↦ x10 j.1) (1 : ℂ))).ofLp
        (fun j ↦ x10 j.1) *
      (U₂ (EuclideanSpace.single (fun j : {i : Fin 4 // i ∈ hLeftᶜ} ↦ x10 j.1) (1 : ℂ))).ofLp
        (fun j ↦ x10 j.1) = 0 := by
    have := congrArg (fun W : UnitaryOp (ZMod 2) (Fin 4) ↦
      (W (EuclideanSpace.single x10 (1 : ℂ))).ofLp x10) heq
    rw [hprod, hcnot] at this
    have hne : Function.update x10 2 (x10 2 + x10 0) ≠ x10 := by
      intro h; have := congrFun h 2; simp [x10, Function.update] at this
    simpa [PiLp.single_apply, hne] using this
  have h3 : (U₁ (EuclideanSpace.single (fun j : {i : Fin 4 // i ∈ hLeft} ↦ x10 j.1) (1 : ℂ))).ofLp
        (fun j ↦ x11 j.1) *
      (U₂ (EuclideanSpace.single (fun j : {i : Fin 4 // i ∈ hLeftᶜ} ↦ x10 j.1) (1 : ℂ))).ofLp
        (fun j ↦ x11 j.1) = 1 := by
    have := congrArg (fun W : UnitaryOp (ZMod 2) (Fin 4) ↦
      (W (EuclideanSpace.single x10 (1 : ℂ))).ofLp x11) heq
    rw [hprod, hcnot] at this
    have hupd : Function.update x11 2 (x11 2 + x11 0) = x10 := by
      ext i; fin_cases i <;> decide
    rw [hupd] at this
    simpa [PiLp.single_apply] using this
  have hU2_eq : (fun j : {i : Fin 4 // i ∈ hLeftᶜ} ↦ x10 j.1) =
      (fun j : {i : Fin 4 // i ∈ hLeftᶜ} ↦ x00 j.1) := by
    ext ⟨i, hi⟩; fin_cases i <;> simp [hLeft, x10, x00] at hi ⊢
  have hU1_eq : (fun j : {i : Fin 4 // i ∈ hLeft} ↦ x11 j.1) =
      (fun j : {i : Fin 4 // i ∈ hLeft} ↦ x10 j.1) := by
    ext ⟨i, hi⟩; fin_cases i <;> simp [hLeft, x11, x10] at hi ⊢
  rw [hU2_eq] at h2
  rw [hU1_eq] at h3
  have hU2_ne : (U₂ (EuclideanSpace.single (fun j : {i : Fin 4 // i ∈ hLeftᶜ} ↦ x00 j.1)
      (1 : ℂ))).ofLp (fun j ↦ x00 j.1) ≠ 0 := right_ne_zero_of_mul (by rw [h1]; exact one_ne_zero)
  have hU1_zero : (U₁ (EuclideanSpace.single (fun j : {i : Fin 4 // i ∈ hLeft} ↦ x10 j.1)
      (1 : ℂ))).ofLp (fun j ↦ x10 j.1) = 0 :=
    (mul_eq_zero.mp h2).resolve_right hU2_ne
  rw [hU1_zero, zero_mul] at h3
  exact zero_ne_one h3

end Papers.arxiv_2502_13889
