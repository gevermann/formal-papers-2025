module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kanat Abdukhalikov, Duy Ho, San Ling,
   Gyanendra K. Verma, "Linear Complementary Pairs of Quasi-Cyclic and Quasi-Twisted Codes",
   arXiv:2504.15231 (v2), https://arxiv.org/abs/2504.15231v2, DOI:
   https://doi.org/10.3934/amc.2026036. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.QuasiTwisted.NormalForm
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.FieldTheory.Finite.Basic

/-!
# Preliminaries, CRT Root Constituents, and Code Constructors (`arXiv:2504.15231v2`, Section 2)

Foundational definitions, preliminary lemmas, Chinese Remainder Theorem root-evaluation constituent
decompositions, Theorem 2.1, and canonical code constructors for
Kanat Abdukhalikov, Duy Ho, San Ling, and Gyanendra K. Verma, *"Linear Complementary Pairs of
Quasi-Cyclic and Quasi-Twisted Codes"* (`arXiv:2504.15231v2`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_15231.coprime_card_iff_cast_ne_zero`,
  `Papers.arxiv_2504_15231.coprime_card_left_iff_cast_ne_zero`: standing coprimality assumption
  $\gcd(m, q) = 1 \iff (m : F) \neq 0$ over a finite field $F$.
* `Papers.arxiv_2504_15231.finrank_add_of_isCompl`,
  `Papers.arxiv_2504_15231.finrank_right_of_isCompl`,
  `Papers.arxiv_2504_15231.isLCD_iff_isCompl_euclideanDual`,
  `Papers.arxiv_2504_15231.lcpSecurityParam`,
  `Papers.arxiv_2504_15231.lcpSecurityParam_euclideanDual`: LCP complementary dimension
  $[n, n - k]$, LCD specialization $D = C^\perp$, and security parameter
  $d_{\mathrm{LCP}} = \min\{d(C), d(D^\perp)\}$ (Section 1 & Section 2 `\label{pre}`).
* `Papers.arxiv_2504_15231.qcRootEvalEquiv`,
  `Papers.arxiv_2504_15231.qcRootConstituent`,
  `Papers.arxiv_2504_15231.qcRootConstituent_span`,
  `Papers.arxiv_2504_15231.qcCodeEquivPiRootConstituent`: CRT evaluation isomorphism
  $a(x) \mapsto (a(\xi^{u_1}), \dots, a(\xi^{u_t}))$, root-evaluated constituent codes
  $C_i \le F(\xi^{u_i})^\ell$, generator span formula, and Eq. (2.1).
* `Papers.arxiv_2504_15231.isCompl_qc_iff_forall_qtConstituent`,
  `Papers.arxiv_2504_15231.isCompl_qc_iff_forall_qcRootConstituent`: **Theorem 2.1**.
* `Papers.arxiv_2504_15231.qtIndexTwoCode`, `Papers.arxiv_2504_15231.qcIndexTwoCode`,
  `Papers.arxiv_2504_15231.IsQCIndexTwoNormalForm`,
  `Papers.arxiv_2504_15231.qtOneGenCode`, `Papers.arxiv_2504_15231.qcOneGenCode`,
  `Papers.arxiv_2504_15231.doubleCirculantCode`: polynomial code constructors and API for
  Sections 3–6, together with Bézout coprimality and systematic-basis minimum-distance lemmas.
-/

public section

namespace Papers.arxiv_2504_15231

open Finset Polynomial TauCeti InformationTheory

/-! ### Standing coprimality hypothesis -/

/-- If `(m : R) ≠ 0` in an additive monoid with one, then `m ≠ 0` (`NeZero m`). -/
theorem neZero_of_cast_ne_zero {R : Type*} [AddMonoidWithOne R] {m : ℕ} (hm : (m : R) ≠ 0) :
    NeZero m :=
  ⟨fun h0 ↦ hm (by rw [h0, Nat.cast_zero])⟩

/-- Over a finite field `F` of cardinality `q = Fintype.card F`, `Nat.Coprime m q` holds if and
only if `(m : F) ≠ 0` (Section 2 `\label{pre}`, $\gcd(m, q) = 1$). -/
theorem coprime_card_iff_cast_ne_zero {F : Type*} [Field F] [Fintype F] {m : ℕ} :
    Nat.Coprime m (Fintype.card F) ↔ (m : F) ≠ 0 := by
  obtain ⟨p, hchar, n, hp, hcard⟩ := FiniteField.card' F
  rw [hcard, Nat.coprime_pow_right_iff n.pos, Nat.coprime_comm, hp.coprime_iff_not_dvd,
    ne_eq, @CharP.cast_eq_zero_iff F _ p hchar m]

/-- Symmetric coprimality bridge `Nat.Coprime (Fintype.card F) m ↔ (m : F) ≠ 0`. -/
theorem coprime_card_left_iff_cast_ne_zero {F : Type*} [Field F] [Fintype F] {m : ℕ} :
    Nat.Coprime (Fintype.card F) m ↔ (m : F) ≠ 0 := by
  rw [Nat.coprime_comm, coprime_card_iff_cast_ne_zero]

/-! ### Linear complementary pairs, dimensions, LCD specialization, and $d_{\mathrm{LCP}}$ -/

/-- For a linear complementary pair `(C, D)` of length-`n` codes over `F`,
`dim C + dim D = n` (Section 2 `\label{pre}`). -/
theorem finrank_add_of_isCompl {F : Type*} [Field F] {n : ℕ} {C D : LinearCode F (Fin n)}
    (h : IsCompl C D) :
    Module.finrank F C + Module.finrank F D = n := by
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq C D
  rw [h.codisjoint.eq_top, h.disjoint.eq_bot, finrank_top, finrank_bot, add_zero,
    Module.finrank_fin_fun] at hdim
  exact hdim.symm

/-- If `(C, D)` is a linear complementary pair and `C` has parameters `[n, k]`, then `D` has
dimension `n - k` (Section 2 `\label{pre}`). -/
theorem finrank_right_of_isCompl {F : Type*} [Field F] {n : ℕ} {C D : LinearCode F (Fin n)}
    (h : IsCompl C D) :
    Module.finrank F D = n - Module.finrank F C := by
  have hsum := finrank_add_of_isCompl h
  omega

/-- LCD codes are precisely linear complementary pairs of the form `(C, C^\perp)`, equivalently
`C ⊓ C^\perp = ⊥` (Section 2 `\label{pre}`). -/
theorem isLCD_iff_isCompl_euclideanDual {F : Type*} [Field F] {n : ℕ}
    (C : LinearCode F (Fin n)) :
    C.IsLCD ↔ IsCompl C C.euclideanDual :=
  Submodule.isLCD_iff_isCompl

/-- The security parameter $d_{\mathrm{LCP}}(C, D) = \min\{d(C), d(D^\perp)\}$ of a pair of linear
codes $(C, D)$ of length $n$ over $F$ (Section 1 & Section 6 `\label{secexample}`). -/
noncomputable def lcpSecurityParam {F : Type*} [CommSemiring F] [DecidableEq F] {n : ℕ}
    (C D : LinearCode F (Fin n)) : ℕ :=
  min (Set.hammingMinDist (C : Set (Fin n → F)))
    (Set.hammingMinDist ((Submodule.euclideanDual D) : Set (Fin n → F)))

/-- Defining equation for `lcpSecurityParam`. -/
theorem lcpSecurityParam_def {F : Type*} [CommSemiring F] [DecidableEq F] {n : ℕ}
    (C D : LinearCode F (Fin n)) :
    lcpSecurityParam C D =
      min (Set.hammingMinDist (C : Set (Fin n → F)))
        (Set.hammingMinDist ((Submodule.euclideanDual D) : Set (Fin n → F))) := (rfl)

@[simp, grind =]
theorem lcpSecurityParam_apply {F : Type*} [CommSemiring F] [DecidableEq F] {n : ℕ}
    (C D : LinearCode F (Fin n)) :
    lcpSecurityParam C D =
      min (Set.hammingMinDist (C : Set (Fin n → F)))
        (Set.hammingMinDist ((Submodule.euclideanDual D) : Set (Fin n → F))) := (rfl)

/-- For $D = C^\perp$ (the LCD specialization), the security parameter
$d_{\mathrm{LCP}}(C, C^\perp)$ equals the minimum Hamming distance $d(C)$ of $C$ alone
(Section 1). -/
theorem lcpSecurityParam_euclideanDual {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (C : LinearCode F (Fin n)) :
    lcpSecurityParam C C.euclideanDual = Set.hammingMinDist (C : Set (Fin n → F)) := by
  rw [lcpSecurityParam_def, Submodule.euclideanDual_euclideanDual, min_self]

/-! ### CRT root-evaluation isomorphism, constituents, Eq. (2.1), and Theorem 2.1 -/

section RootConstituents

/-- Given a factorization `∏ i, f i = X ^ m - C 1` into pairwise coprime irreducible polynomials
over `F` and elements `ξ : E` and `u : ι → ℕ` in an extension field `E / F` such that `ξ ^ u i` is
a root of `f i`, the CRT evaluation `F`-algebra isomorphism
`(F[X] ⧸ Ideal.span {X ^ m - C 1}) ≃ₐ[F] ∀ i, F⟮ξ ^ u i⟯` sending `a(x)` to `(a(ξ ^ u_1), ...)`
(Section 2 `\label{pre}`). -/
noncomputable def qcRootEvalEquiv {F E ι : Type*} [Field F] [Field E] [Algebra F E] [Fintype ι]
    {m : ℕ} {f : ι → F[X]} (hirr : ∀ i, Irreducible (f i))
    (hf_cop : Pairwise (Function.onFun IsCoprime f)) (hf_prod : ∏ i, f i = X ^ m - C (1 : F))
    {ξ : E} {u : ι → ℕ} (hroot : ∀ i, aeval (ξ ^ u i) (f i) = 0) :
    (F[X] ⧸ Ideal.span ({X ^ m - C (1 : F)} : Set F[X])) ≃ₐ[F]
      ∀ i : ι, IntermediateField.adjoin F ({ξ ^ u i} : Set E) :=
  (polyQuotCRTEquiv hf_cop hf_prod).trans
    (AlgEquiv.piCongrRight fun i ↦ polyQuotEquivAdjoin (hirr i) (hroot i))

/-- Defining equation for `qcRootEvalEquiv` on `Ideal.Quotient.mk _ a`. -/
theorem qcRootEvalEquiv_mk_def {F E ι : Type*} [Field F] [Field E] [Algebra F E] [Fintype ι]
    {m : ℕ} {f : ι → F[X]} (hirr : ∀ i, Irreducible (f i))
    (hf_cop : Pairwise (Function.onFun IsCoprime f)) (hf_prod : ∏ i, f i = X ^ m - C (1 : F))
    {ξ : E} {u : ι → ℕ} (hroot : ∀ i, aeval (ξ ^ u i) (f i) = 0) (a : F[X]) (i : ι) :
    (qcRootEvalEquiv hirr hf_cop hf_prod hroot
      (Ideal.Quotient.mk (Ideal.span ({X ^ m - C (1 : F)} : Set F[X])) a) i : E) =
        aeval (ξ ^ u i) a := by
  simp [qcRootEvalEquiv]

@[simp, grind =]
theorem coe_qcRootEvalEquiv_mk {F E ι : Type*} [Field F] [Field E] [Algebra F E] [Fintype ι]
    {m : ℕ} {f : ι → F[X]} (hirr : ∀ i, Irreducible (f i))
    (hf_cop : Pairwise (Function.onFun IsCoprime f)) (hf_prod : ∏ i, f i = X ^ m - C (1 : F))
    {ξ : E} {u : ι → ℕ} (hroot : ∀ i, aeval (ξ ^ u i) (f i) = 0) (a : F[X]) (i : ι) :
    (qcRootEvalEquiv hirr hf_cop hf_prod hroot
      (Ideal.Quotient.mk (Ideal.span ({X ^ m - C (1 : F)} : Set F[X])) a) i : E) =
        aeval (ξ ^ u i) a :=
  qcRootEvalEquiv_mk_def hirr hf_cop hf_prod hroot a i

/-- The `i`-th root-evaluated constituent $C_i \le F(\xi^u)^\ell$ of an $R$-submodule
$M \le (F[X] \mathbin{/\!\!} \langle X^m - 1 \rangle)^\ell$ (Section 2, Eq. `\eqref{crtC}`). -/
noncomputable def qcRootConstituent {F E : Type*} [Field F] [Field E] [Algebra F E]
    {m ℓ : ℕ} {p : F[X]} (hp : Irreducible p) (hp_dvd : p ∣ X ^ m - C (1 : F))
    {ξ : E} {u : ℕ} (hroot : aeval (ξ ^ u) p = 0)
    (M : Submodule (F[X] ⧸ Ideal.span ({X ^ m - C (1 : F)} : Set F[X]))
      (Fin ℓ → (F[X] ⧸ Ideal.span ({X ^ m - C (1 : F)} : Set F[X])))) :
    Submodule (IntermediateField.adjoin F ({ξ ^ u} : Set E))
      (Fin ℓ → IntermediateField.adjoin F ({ξ ^ u} : Set E)) where
  carrier :=
    (fun (v : Fin ℓ → (F[X] ⧸ Ideal.span ({p} : Set F[X]))) j ↦
      polyQuotEquivAdjoin hp hroot (v j)) ''
        (qtConstituent hp_dvd M : Set (Fin ℓ → (F[X] ⧸ Ideal.span ({p} : Set F[X]))))
  zero_mem' := ⟨0, Submodule.zero_mem _, funext fun _ ↦ map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨v₁, hv₁, rfl⟩ ⟨v₂, hv₂, rfl⟩
    exact ⟨v₁ + v₂, Submodule.add_mem _ hv₁ hv₂, funext fun _ ↦ map_add _ _ _⟩
  smul_mem' c _ := by
    rintro ⟨v, hv, rfl⟩
    refine ⟨(polyQuotEquivAdjoin hp hroot).symm c • v, Submodule.smul_mem _ _ hv, funext fun j ↦ ?_⟩
    simp [Pi.smul_apply, smul_eq_mul, map_mul]

/-- Membership characterization for `qcRootConstituent`. -/
@[simp, grind =]
theorem mem_qcRootConstituent_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    {m ℓ : ℕ} {p : F[X]} (hp : Irreducible p) (hp_dvd : p ∣ X ^ m - C (1 : F))
    {ξ : E} {u : ℕ} (hroot : aeval (ξ ^ u) p = 0)
    {M : Submodule (F[X] ⧸ Ideal.span ({X ^ m - C (1 : F)} : Set F[X]))
      (Fin ℓ → (F[X] ⧸ Ideal.span ({X ^ m - C (1 : F)} : Set F[X])))}
    {w : Fin ℓ → IntermediateField.adjoin F ({ξ ^ u} : Set E)} :
    w ∈ qcRootConstituent hp hp_dvd hroot M ↔
      (fun j ↦ (polyQuotEquivAdjoin hp hroot).symm (w j)) ∈ qtConstituent hp_dvd M := by
  change (∃ v ∈ qtConstituent hp_dvd M, (fun j ↦ polyQuotEquivAdjoin hp hroot (v j)) = w) ↔ _
  refine ⟨fun ⟨v, hv, hvw⟩ ↦ ?_, fun hw ↦ ⟨_, hw, funext fun j ↦
    (polyQuotEquivAdjoin hp hroot).apply_symm_apply (w j)⟩⟩
  subst hvw
  convert hv using 1
  ext j
  exact (polyQuotEquivAdjoin hp hroot).symm_apply_apply (v j)

/-- Generator span formula for `qcRootConstituent`: if $M$ is generated by polynomial $\ell$-tuples
$\{(a_{b,1}(x), \dots, a_{b,\ell}(x)) : b\}$, then
$C_i = \mathrm{Span}_{F(\xi^{u_i})} \{(a_{b,1}(\xi^{u_i}), \dots, a_{b,\ell}(\xi^{u_i})) : b\}$
(Section 2 `\label{pre}`, L144–151). -/
theorem qcRootConstituent_span {F E κ : Type*} [Field F] [Field E] [Algebra F E]
    {m ℓ : ℕ} {p : F[X]} (hp : Irreducible p) (hp_dvd : p ∣ X ^ m - C (1 : F))
    {ξ : E} {u : ℕ} (hroot : aeval (ξ ^ u) p = 0) (a : κ → Fin ℓ → F[X]) :
    qcRootConstituent hp hp_dvd hroot
      (Submodule.span (F[X] ⧸ Ideal.span ({X ^ m - C (1 : F)} : Set F[X]))
        (Set.range fun b j ↦
          Ideal.Quotient.mk (Ideal.span ({X ^ m - C (1 : F)} : Set F[X])) (a b j))) =
      Submodule.span (IntermediateField.adjoin F ({ξ ^ u} : Set E))
        (Set.range fun b j ↦
          ⟨aeval (ξ ^ u) (a b j),
            IntermediateField.algebra_adjoin_le_adjoin F ({ξ ^ u} : Set E)
              ((a b j).aeval_mem_adjoin_singleton F (ξ ^ u))⟩) := by
  refine le_antisymm (fun w hw ↦ ?_) (Submodule.span_le.mpr ?_)
  · rw [mem_qcRootConstituent_iff, qtConstituent_span, ← Set.range_comp] at hw
    have hmem : ∀ z ∈ Submodule.span (F[X] ⧸ Ideal.span ({p} : Set F[X]))
        (Set.range fun b j ↦ Ideal.Quotient.factor
          (Ideal.span_singleton_le_span_singleton.mpr hp_dvd) (Ideal.Quotient.mk _ (a b j))),
        (fun j ↦ polyQuotEquivAdjoin hp hroot (z j)) ∈
          Submodule.span (IntermediateField.adjoin F ({ξ ^ u} : Set E))
            (Set.range fun b j ↦ ⟨aeval (ξ ^ u) (a b j),
              IntermediateField.algebra_adjoin_le_adjoin F ({ξ ^ u} : Set E)
                ((a b j).aeval_mem_adjoin_singleton F (ξ ^ u))⟩) := fun z hz ↦ by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨b, rfl⟩
        refine Submodule.subset_span ⟨b, funext fun j ↦ ?_⟩
        dsimp only
        rw [Ideal.Quotient.factor_mk, polyQuotEquivAdjoin_def]
      · convert Submodule.zero_mem _ using 1
        exact funext fun _ ↦ map_zero _
      · intro x y _ _ hx hy
        convert Submodule.add_mem _ hx hy using 1
        exact funext fun j ↦ map_add _ (x j) (y j)
      · intro r x _ hx
        convert Submodule.smul_mem _ (polyQuotEquivAdjoin hp hroot r) hx using 1
        exact funext fun j ↦ map_mul _ r (x j)
    have hw' := hmem _ hw
    convert hw' using 1
    exact funext fun j ↦ ((polyQuotEquivAdjoin hp hroot).apply_symm_apply (w j)).symm
  · rintro _ ⟨b, rfl⟩
    rw [SetLike.mem_coe, mem_qcRootConstituent_iff, qtConstituent_span]
    refine Submodule.subset_span ⟨fun j ↦ Ideal.Quotient.mk _ (a b j),
      ⟨b, rfl⟩, funext fun j ↦ ?_⟩
    dsimp only
    rw [Ideal.Quotient.factor_mk]
    exact (((polyQuotEquivAdjoin hp hroot).symm_apply_eq).mpr
      (polyQuotEquivAdjoin_def hp hroot (a b j)).symm).symm

/-- CRT direct-sum decomposition $C \simeq_F \bigoplus_{i=1}^t C_i$ into root-evaluated
constituent codes over $F(\xi^{u_i})$ (Eq. (2.1)). -/
noncomputable def qcCodeEquivPiRootConstituent {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype ι] (m ℓ : ℕ) [NeZero m] {f : ι → F[X]} (hirr : ∀ i, Irreducible (f i))
    (hf_cop : Pairwise (Function.onFun IsCoprime f))
    (hf_prod : ∏ i, f i = X ^ m - C (1 : F))
    {ξ : E} {u : ι → ℕ} (hroot : ∀ i, aeval (ξ ^ u i) (f i) = 0)
    (M : Submodule (F[X] ⧸ Ideal.span ({X ^ m - C (1 : F)} : Set F[X]))
      (Fin ℓ → (F[X] ⧸ Ideal.span ({X ^ m - C (1 : F)} : Set F[X])))) :
    (qtCodeOfSubmodule F m ℓ 1 M) ≃ₗ[F]
      ∀ i : ι,
        (qcRootConstituent (hirr i) (dvd_of_prod_eq hf_prod i) (hroot i) M).restrictScalars F :=
  (qtCodeEquivPiConstituent m ℓ 1 hf_cop hf_prod M).trans
    (LinearEquiv.piCongrRight fun i ↦
      { toFun := fun v ↦
          ⟨fun j ↦ polyQuotEquivAdjoin (hirr i) (hroot i) (v.1 j), by
            rw [Submodule.restrictScalars_mem, mem_qcRootConstituent_iff]
            have hv : v.1 ∈ qtConstituent (dvd_of_prod_eq hf_prod i) M := v.2
            convert hv using 1
            exact _root_.funext fun j ↦
              (polyQuotEquivAdjoin (hirr i) (hroot i)).symm_apply_apply (v.1 j)⟩
        invFun := fun w ↦
          ⟨fun j ↦ (polyQuotEquivAdjoin (hirr i) (hroot i)).symm (w.1 j),
            (mem_qcRootConstituent_iff (hirr i) (dvd_of_prod_eq hf_prod i) (hroot i)).mp w.2⟩
        left_inv := fun v ↦ Subtype.ext (funext fun j ↦
          (polyQuotEquivAdjoin (hirr i) (hroot i)).symm_apply_apply (v.1 j))
        right_inv := fun w ↦ Subtype.ext (funext fun j ↦
          (polyQuotEquivAdjoin (hirr i) (hroot i)).apply_symm_apply (w.1 j))
        map_add' := fun a b ↦ Subtype.ext (funext fun j ↦ map_add _ (a.1 j) (b.1 j))
        map_smul' := fun c a ↦ Subtype.ext (funext fun j ↦
          (polyQuotEquivAdjoin (hirr i) (hroot i)).toLinearMap.map_smul c (a.1 j)) })

private lemma isCompl_qcRootConstituent_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    {m ℓ : ℕ} {p : F[X]} (hp : Irreducible p) (hp_dvd : p ∣ X ^ m - C (1 : F))
    {ξ : E} {u : ℕ} (hroot : aeval (ξ ^ u) p = 0)
    (M N : Submodule (F[X] ⧸ Ideal.span ({X ^ m - C (1 : F)} : Set F[X]))
      (Fin ℓ → (F[X] ⧸ Ideal.span ({X ^ m - C (1 : F)} : Set F[X])))) :
    IsCompl (qcRootConstituent hp hp_dvd hroot M) (qcRootConstituent hp hp_dvd hroot N) ↔
      IsCompl (qtConstituent hp_dvd M) (qtConstituent hp_dvd N) := by
  have hdisj : Disjoint (qcRootConstituent hp hp_dvd hroot M)
      (qcRootConstituent hp hp_dvd hroot N) ↔
      Disjoint (qtConstituent hp_dvd M) (qtConstituent hp_dvd N) := by
    simp only [Submodule.disjoint_def, mem_qcRootConstituent_iff]
    refine ⟨fun h v hvM hvN ↦ ?_, fun h w hwM hwN ↦ ?_⟩
    · have hw := h (fun j ↦ polyQuotEquivAdjoin hp hroot (v j))
        (by simpa using hvM) (by simpa using hvN)
      exact funext fun j ↦
        (polyQuotEquivAdjoin hp hroot).injective (by simpa using congr_fun hw j)
    · have hv := h _ hwM hwN
      exact funext fun j ↦
        (polyQuotEquivAdjoin hp hroot).symm.injective (by simpa using congr_fun hv j)
  have hcod : Codisjoint (qcRootConstituent hp hp_dvd hroot M)
      (qcRootConstituent hp hp_dvd hroot N) ↔
      Codisjoint (qtConstituent hp_dvd M) (qtConstituent hp_dvd N) := by
    simp only [codisjoint_iff, Submodule.eq_top_iff', Submodule.mem_sup,
      mem_qcRootConstituent_iff]
    refine ⟨fun h v ↦ ?_, fun h w ↦ ?_⟩
    · obtain ⟨a, ha, b, hb, hab⟩ := h (fun j ↦ polyQuotEquivAdjoin hp hroot (v j))
      exact ⟨_, ha, _, hb, funext fun j ↦ by
        simpa [← map_add] using congrArg (polyQuotEquivAdjoin hp hroot).symm (congr_fun hab j)⟩
    · obtain ⟨a, ha, b, hb, hab⟩ := h (fun j ↦ (polyQuotEquivAdjoin hp hroot).symm (w j))
      exact ⟨fun j ↦ polyQuotEquivAdjoin hp hroot (a j), by simpa using ha,
        fun j ↦ polyQuotEquivAdjoin hp hroot (b j), by simpa using hb,
        funext fun j ↦ by
          simpa [← map_add] using congrArg (polyQuotEquivAdjoin hp hroot) (congr_fun hab j)⟩
  rw [isCompl_iff, isCompl_iff, hdisj, hcod]

/-- **Theorem 2.1 (`\label{qclcp}`, quotient-constituent form)**: Let $C$ and $D$ be quasi-cyclic
codes of length $m\ell$ and index $\ell$ over $F$ with CRT decompositions
$C \cong \bigoplus_i C_i$ and $D \cong \bigoplus_i D_i$. Then $(C, D)$ is a linear complementary
pair of codes if and only if $(C_i, D_i)$ is a linear complementary pair for every $i$. -/
theorem isCompl_qc_iff_forall_qtConstituent {F ι : Type*} [Field F] [Fintype ι]
    {m ℓ : ℕ} [NeZero m] [NeZero ℓ] {f : ι → F[X]}
    (hf_cop : Pairwise (Function.onFun IsCoprime f))
    (hf_prod : ∏ i, f i = X ^ m - C ((1 : Fˣ) : F))
    {C D : LinearCode F (Fin (m * ℓ))}
    (hC : IsQuasiCyclicCode ℓ C) (hD : IsQuasiCyclicCode ℓ D) :
    IsCompl C D ↔
      ∀ i : ι,
        IsCompl
          (qtConstituent (dvd_of_prod_eq hf_prod i)
            (qtSubmoduleOfCode m ℓ (isQuasiTwistedCode_one_left_iff_isQuasiCyclicCode.mpr hC)))
          (qtConstituent (dvd_of_prod_eq hf_prod i)
            (qtSubmoduleOfCode m ℓ (isQuasiTwistedCode_one_left_iff_isQuasiCyclicCode.mpr hD))) :=
  isCompl_isQuasiTwistedCode_iff_forall_qtConstituent hf_cop hf_prod
    (isQuasiTwistedCode_one_left_iff_isQuasiCyclicCode.mpr hC)
    (isQuasiTwistedCode_one_left_iff_isQuasiCyclicCode.mpr hD)

/-- **Theorem 2.1 (`\label{qclcp}`, root-evaluation constituent form)**: For quasi-cyclic
submodules $M, N \le (F[X] \mathbin{/\!\!} \langle X^m - 1 \rangle)^\ell$ with root-evaluated
constituents $C_i, D_i \le F(\xi^{u_i})^\ell$, the codes of $M$ and $N$ form a linear complementary
pair if and only if $(C_i, D_i)$ is a linear complementary pair for every $i$. -/
theorem isCompl_qc_iff_forall_qcRootConstituent {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype ι] {m ℓ : ℕ} [NeZero m] {f : ι → F[X]} (hirr : ∀ i, Irreducible (f i))
    (hf_cop : Pairwise (Function.onFun IsCoprime f)) (hf_prod : ∏ i, f i = X ^ m - C (1 : F))
    {ξ : E} {u : ι → ℕ} (hroot : ∀ i, aeval (ξ ^ u i) (f i) = 0)
    (M N : Submodule (F[X] ⧸ Ideal.span ({X ^ m - C (1 : F)} : Set F[X]))
      (Fin ℓ → (F[X] ⧸ Ideal.span ({X ^ m - C (1 : F)} : Set F[X])))) :
    IsCompl (qtCodeOfSubmodule F m ℓ 1 M) (qtCodeOfSubmodule F m ℓ 1 N) ↔
      ∀ i : ι,
        IsCompl (qcRootConstituent (hirr i) (dvd_of_prod_eq hf_prod i) (hroot i) M)
          (qcRootConstituent (hirr i) (dvd_of_prod_eq hf_prod i) (hroot i) N) := by
  rw [isCompl_qtCodeOfSubmodule_iff, isCompl_iff_forall_qtConstituent hf_cop hf_prod]
  exact forall_congr' fun i ↦
    (isCompl_qcRootConstituent_iff (hirr i) (dvd_of_prod_eq hf_prod i) (hroot i) M N).symm

end RootConstituents

/-! ### Index-2 quasi-twisted, quasi-cyclic, one-generator, and double circulant codes -/

section CodeConstructors

/-- Index-2 $\lambda$-quasi-twisted code of length $2m$ (`m * 2`) over `F` generated by
`(g₁₁(x), g₁₂(x))` and `(0, g₂₂(x))` in $(F[X] \mathbin{/\!\!} \langle X^m - \lambda \rangle)^2$
(Section 5 `\label{secqtlcp}`). -/
noncomputable def qtIndexTwoCode (F : Type*) [Field F] (m : ℕ) [NeZero m] (lam : F)
    (g₁₁ g₁₂ g₂₂ : F[X]) : LinearCode F (Fin (m * 2)) :=
  qtCodeOfSubmodule F m 2 lam (qtIndexTwoSubmodule (X ^ m - C lam) g₁₁ g₁₂ g₂₂)

/-- Defining equation for `qtIndexTwoCode`. -/
theorem qtIndexTwoCode_def (F : Type*) [Field F] (m : ℕ) [NeZero m] (lam : F)
    (g₁₁ g₁₂ g₂₂ : F[X]) :
    qtIndexTwoCode F m lam g₁₁ g₁₂ g₂₂ =
      qtCodeOfSubmodule F m 2 lam (qtIndexTwoSubmodule (X ^ m - C lam) g₁₁ g₁₂ g₂₂) := (rfl)

@[simp, grind =]
theorem mem_qtIndexTwoCode_iff {F : Type*} [Field F] {m : ℕ} [NeZero m] {lam : F}
    {g₁₁ g₁₂ g₂₂ : F[X]} {v : Fin (m * 2) → F} :
    v ∈ qtIndexTwoCode F m lam g₁₁ g₁₂ g₂₂ ↔
      qtQuotLinearEquiv F m 2 lam v ∈ qtIndexTwoSubmodule (X ^ m - C lam) g₁₁ g₁₂ g₂₂ :=
  mem_qtCodeOfSubmodule_iff

/-- When `lam : Fˣ`, `qtIndexTwoCode F m (lam : F) g₁₁ g₁₂ g₂₂` is `(lam, 2)`-quasi-twisted. -/
theorem isQuasiTwistedCode_qtIndexTwoCode {F : Type*} [Field F] {m : ℕ} [NeZero m] (lam : Fˣ)
    (g₁₁ g₁₂ g₂₂ : F[X]) :
    IsQuasiTwistedCode lam 2 (qtIndexTwoCode F m (lam : F) g₁₁ g₁₂ g₂₂) :=
  isQuasiTwistedCode_qtCodeOfSubmodule lam _

/-- Index-2 quasi-cyclic code of length $2m$ (`m * 2`) over `F` generated by `(g₁₁(x), g₁₂(x))`
and `(0, g₂₂(x))` in $(F[X] \mathbin{/\!\!} \langle X^m - 1 \rangle)^2$
(Section 3 `\label{secgen2lcp}`). -/
noncomputable def qcIndexTwoCode (F : Type*) [Field F] (m : ℕ) [NeZero m]
    (g₁₁ g₁₂ g₂₂ : F[X]) : LinearCode F (Fin (m * 2)) :=
  qtIndexTwoCode F m 1 g₁₁ g₁₂ g₂₂

/-- Defining equation for `qcIndexTwoCode`. -/
theorem qcIndexTwoCode_def (F : Type*) [Field F] (m : ℕ) [NeZero m]
    (g₁₁ g₁₂ g₂₂ : F[X]) :
    qcIndexTwoCode F m g₁₁ g₁₂ g₂₂ = qtIndexTwoCode F m 1 g₁₁ g₁₂ g₂₂ := (rfl)

/-- Unfolding `qcIndexTwoCode` to `qtCodeOfSubmodule`. -/
theorem qcIndexTwoCode_eq_qtCodeOfSubmodule (F : Type*) [Field F] (m : ℕ) [NeZero m]
    (g₁₁ g₁₂ g₂₂ : F[X]) :
    qcIndexTwoCode F m g₁₁ g₁₂ g₂₂ =
      qtCodeOfSubmodule F m 2 1 (qtIndexTwoSubmodule (X ^ m - C (1 : F)) g₁₁ g₁₂ g₂₂) := (rfl)

/-- Every `qcIndexTwoCode F m g₁₁ g₁₂ g₂₂` is index-2 quasi-cyclic. -/
theorem isQuasiCyclicCode_qcIndexTwoCode {F : Type*} [Field F] {m : ℕ} [NeZero m]
    (g₁₁ g₁₂ g₂₂ : F[X]) :
    IsQuasiCyclicCode 2 (qcIndexTwoCode F m g₁₁ g₁₂ g₂₂) :=
  isQuasiTwistedCode_one_left_iff_isQuasiCyclicCode.mp
    (isQuasiTwistedCode_qtIndexTwoCode (1 : Fˣ) g₁₁ g₁₂ g₂₂)

/-- Lally–Fitzpatrick upper-triangular normal-form condition $(\ast)$ for index-2 quasi-cyclic
codes (Section 3, Theorem 3.1 `\label{qc2}`, L170–174):
$g_{11}(x) \mid (x^m - 1)$, $g_{22}(x) \mid (x^m - 1)$, $\deg g_{12}(x) < \deg g_{22}(x)$, and
$g_{11}(x) g_{22}(x) \mid (x^m - 1) g_{12}(x)$. -/
def IsQCIndexTwoNormalForm {F : Type*} [Field F] (m : ℕ) (g₁₁ g₁₂ g₂₂ : F[X]) : Prop :=
  g₁₁ ∣ X ^ m - 1 ∧ g₂₂ ∣ X ^ m - 1 ∧ g₁₂.degree < g₂₂.degree ∧
    g₁₁ * g₂₂ ∣ (X ^ m - 1) * g₁₂

/-- Defining equation for `IsQCIndexTwoNormalForm`. -/
theorem isQCIndexTwoNormalForm_def {F : Type*} [Field F] (m : ℕ) (g₁₁ g₁₂ g₂₂ : F[X]) :
    IsQCIndexTwoNormalForm m g₁₁ g₁₂ g₂₂ =
      (g₁₁ ∣ X ^ m - 1 ∧ g₂₂ ∣ X ^ m - 1 ∧ g₁₂.degree < g₂₂.degree ∧
        g₁₁ * g₂₂ ∣ (X ^ m - 1) * g₁₂) := (rfl)

@[simp, grind =]
theorem isQCIndexTwoNormalForm_iff {F : Type*} [Field F] {m : ℕ} {g₁₁ g₁₂ g₂₂ : F[X]} :
    IsQCIndexTwoNormalForm m g₁₁ g₁₂ g₂₂ ↔
      g₁₁ ∣ X ^ m - 1 ∧ g₂₂ ∣ X ^ m - 1 ∧ g₁₂.degree < g₂₂.degree ∧
        g₁₁ * g₂₂ ∣ (X ^ m - 1) * g₁₂ := Iff.rfl

/-- Bridge between `IsQCIndexTwoNormalForm m` and `IsIndexTwoQTNormalForm (X ^ m - C 1)`. -/
theorem isQCIndexTwoNormalForm_iff_isIndexTwoQTNormalForm {F : Type*} [Field F] {m : ℕ}
    {g₁₁ g₁₂ g₂₂ : F[X]} :
    IsQCIndexTwoNormalForm m g₁₁ g₁₂ g₂₂ ↔
      IsIndexTwoQTNormalForm (X ^ m - C (1 : F)) g₁₁ g₁₂ g₂₂ := by
  simp [C_1]

/-- One-generator submodule of `(R[X] ⧸ Ideal.span {P})^2` generated by `(mk g₁₁, mk g₁₂)`. -/
noncomputable def qtOneGenSubmodule {R : Type*} [CommRing R] (P g₁₁ g₁₂ : R[X]) :
    Submodule (R[X] ⧸ Ideal.span ({P} : Set R[X]))
      (Fin 2 → (R[X] ⧸ Ideal.span ({P} : Set R[X]))) :=
  Submodule.span (R[X] ⧸ Ideal.span ({P} : Set R[X]))
    {![Ideal.Quotient.mk (Ideal.span ({P} : Set R[X])) g₁₁,
       Ideal.Quotient.mk (Ideal.span ({P} : Set R[X])) g₁₂]}

/-- Defining equation for `qtOneGenSubmodule`. -/
theorem qtOneGenSubmodule_def {R : Type*} [CommRing R] (P g₁₁ g₁₂ : R[X]) :
    qtOneGenSubmodule P g₁₁ g₁₂ =
      Submodule.span (R[X] ⧸ Ideal.span ({P} : Set R[X]))
        {![Ideal.Quotient.mk (Ideal.span ({P} : Set R[X])) g₁₁,
           Ideal.Quotient.mk (Ideal.span ({P} : Set R[X])) g₁₂]} := (rfl)

/-- One-generator index-2 $\lambda$-quasi-twisted code of length $2m$ generated by
`(g₁₁(x), g₁₂(x))` (Section 5, Theorem 5.4 `\label{gen1qtlcp}`). -/
noncomputable def qtOneGenCode (F : Type*) [Field F] (m : ℕ) [NeZero m] (lam : F)
    (g₁₁ g₁₂ : F[X]) : LinearCode F (Fin (m * 2)) :=
  qtCodeOfSubmodule F m 2 lam (qtOneGenSubmodule (X ^ m - C lam) g₁₁ g₁₂)

/-- Defining equation for `qtOneGenCode`. -/
theorem qtOneGenCode_def (F : Type*) [Field F] (m : ℕ) [NeZero m] (lam : F)
    (g₁₁ g₁₂ : F[X]) :
    qtOneGenCode F m lam g₁₁ g₁₂ =
      qtCodeOfSubmodule F m 2 lam (qtOneGenSubmodule (X ^ m - C lam) g₁₁ g₁₂) := (rfl)

/-- When `lam : Fˣ`, `qtOneGenCode F m (lam : F) g₁₁ g₁₂` is `(lam, 2)`-quasi-twisted. -/
theorem isQuasiTwistedCode_qtOneGenCode {F : Type*} [Field F] {m : ℕ} [NeZero m] (lam : Fˣ)
    (g₁₁ g₁₂ : F[X]) :
    IsQuasiTwistedCode lam 2 (qtOneGenCode F m (lam : F) g₁₁ g₁₂) :=
  isQuasiTwistedCode_qtCodeOfSubmodule lam _

/-- One-generator index-2 quasi-cyclic code of length $2m$ generated by `(g₁₁(x), g₁₂(x))`
(Section 4 `\label{secgen1lcp}`). -/
noncomputable def qcOneGenCode (F : Type*) [Field F] (m : ℕ) [NeZero m]
    (g₁₁ g₁₂ : F[X]) : LinearCode F (Fin (m * 2)) :=
  qtOneGenCode F m 1 g₁₁ g₁₂

/-- Defining equation for `qcOneGenCode`. -/
theorem qcOneGenCode_def (F : Type*) [Field F] (m : ℕ) [NeZero m] (g₁₁ g₁₂ : F[X]) :
    qcOneGenCode F m g₁₁ g₁₂ = qtOneGenCode F m 1 g₁₁ g₁₂ := (rfl)

/-- Every `qcOneGenCode F m g₁₁ g₁₂` is index-2 quasi-cyclic. -/
theorem isQuasiCyclicCode_qcOneGenCode {F : Type*} [Field F] {m : ℕ} [NeZero m]
    (g₁₁ g₁₂ : F[X]) :
    IsQuasiCyclicCode 2 (qcOneGenCode F m g₁₁ g₁₂) :=
  isQuasiTwistedCode_one_left_iff_isQuasiCyclicCode.mp
    (isQuasiTwistedCode_qtOneGenCode (1 : Fˣ) g₁₁ g₁₂)

/-- Double circulant (DC) code of length $2m$ generated by $\langle (1, a(x)) \rangle \in R^2$
(Section 4, L529). -/
noncomputable def doubleCirculantCode (F : Type*) [Field F] (m : ℕ) [NeZero m] (a : F[X]) :
    LinearCode F (Fin (m * 2)) :=
  qcOneGenCode F m 1 a

/-- Defining equation for `doubleCirculantCode`. -/
theorem doubleCirculantCode_def (F : Type*) [Field F] (m : ℕ) [NeZero m] (a : F[X]) :
    doubleCirculantCode F m a = qcOneGenCode F m 1 a := (rfl)

/-- Every `doubleCirculantCode F m a` is index-2 quasi-cyclic. -/
theorem isQuasiCyclicCode_doubleCirculantCode {F : Type*} [Field F] {m : ℕ} [NeZero m]
    (a : F[X]) :
    IsQuasiCyclicCode 2 (doubleCirculantCode F m a) :=
  isQuasiCyclicCode_qcOneGenCode 1 a

end CodeConstructors

/-! ### Bézout coprimality and systematic-basis minimum distance certificates -/

section Certificates

/-- Bézout witness for `polyGcd p q = 1`: if `u * p + v * q = 1`, then `polyGcd p q = 1`. -/
theorem polyGcd_eq_one_of_bezout {F : Type*} [Field F] {p q : F[X]} (u v : F[X])
    (h : u * p + v * q = 1) : polyGcd p q = 1 :=
  polyGcd_eq_one_iff_isCoprime.mpr ⟨u, v, h⟩

/-- Three-polynomial Bézout witness: if `u * p + v * q + w * r = 1`, then
`polyGcd (polyGcd p q) r = 1`. -/
theorem polyGcd3_eq_one_of_bezout {F : Type*} [Field F] {p q r : F[X]} (u v w : F[X])
    (h : u * p + v * q + w * r = 1) : polyGcd (polyGcd p q) r = 1 := by
  have hne : polyGcd p q ≠ 0 ∨ r ≠ 0 := by
    by_contra h0; push Not at h0
    have hpq := polyGcd_eq_zero_iff.mp h0.1
    rw [hpq.1, hpq.2, h0.2, mul_zero, mul_zero, mul_zero, add_zero, add_zero] at h
    exact zero_ne_one h
  refine (monic_polyGcd hne).eq_one_of_isUnit (isUnit_of_dvd_one ?_)
  rw [← h]
  have hp : polyGcd (polyGcd p q) r ∣ p :=
    (polyGcd_dvd_left _ _).trans (polyGcd_dvd_left p q)
  have hq : polyGcd (polyGcd p q) r ∣ q :=
    (polyGcd_dvd_left _ _).trans (polyGcd_dvd_right p q)
  have hr : polyGcd (polyGcd p q) r ∣ r := polyGcd_dvd_right _ r
  exact dvd_add (dvd_add (hp.mul_left u) (hq.mul_left v)) (hr.mul_left w)

/-- If `E : LinearCode F (Fin n)` has dimension `k`, `G : Fin k → Fin n → F` consists of codewords
in `E`, and `piv : Fin k → Fin n` is an information set (`G j (piv j') = if j = j' then 1 else 0`),
then every codeword `v ∈ E` expands uniquely as `v = ∑ j, v (piv j) • G j`. -/
theorem eq_sum_of_systematic_rows {F : Type*} [Field F] {n k : ℕ} {E : LinearCode F (Fin n)}
    (hdim : Module.finrank F E = k) (G : Fin k → Fin n → F) (hG : ∀ j, G j ∈ E)
    (piv : Fin k → Fin n) (hpiv : ∀ j j' : Fin k, G j (piv j') = if j = j' then 1 else 0) :
    ∀ v ∈ E, v = ∑ j : Fin k, v (piv j) • G j := by
  let Ψ : (Fin k → F) →ₗ[F] E :=
    { toFun := fun c ↦ ⟨∑ j : Fin k, c j • G j, E.sum_mem fun j _ ↦ E.smul_mem (c j) (hG j)⟩
      map_add' := fun a b ↦ Subtype.ext (by simp [add_smul, Finset.sum_add_distrib])
      map_smul' := fun r a ↦ Subtype.ext (by simp [Finset.smul_sum, mul_smul]) }
  have hΨ_piv : ∀ (c : Fin k → F) (j' : Fin k), (Ψ c : Fin n → F) (piv j') = c j' := fun c j' ↦ by
    change (∑ j : Fin k, c j • G j) (piv j') = c j'
    simp [hpiv]
  have hΨ_inj : Function.Injective Ψ := fun a b hab ↦
    funext fun j' ↦ by rw [← hΨ_piv a j', ← hΨ_piv b j', hab]
  have hrange : LinearMap.range Ψ = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      ((LinearMap.finrank_range_of_inj hΨ_inj).trans
        (by rw [Module.finrank_fin_fun, hdim]))
  intro v hv
  obtain ⟨c, hc⟩ := LinearMap.mem_range.mp (hrange ▸ (Submodule.mem_top : (⟨v, hv⟩ : E) ∈ ⊤))
  have hc_eq : ∀ j' : Fin k, c j' = v (piv j') := fun j' ↦ by
    rw [← hΨ_piv c j', hc]
  have hv_eq : ∑ j : Fin k, c j • G j = v := congrArg Subtype.val hc
  simpa only [hc_eq] using hv_eq.symm

/-- Membership criterion for `qtIndexTwoCode F m lam g₁₁ g₁₂ g₂₂`: if `p, q : F[X]` and `v`
deinterleaves modulo `X ^ m - C lam` to `p * (g₁₁, g₁₂) + q * (0, g₂₂)`, i.e.,
`X ^ m - C lam` divides both `(codewordToPoly (qtDeinterleave v 0)) - p * g₁₁` and
`(codewordToPoly (qtDeinterleave v 1)) - (p * g₁₂ + q * g₂₂)`, then `v` belongs to
`qtIndexTwoCode F m lam g₁₁ g₁₂ g₂₂`. -/
theorem mem_qtIndexTwoCode_of_dvd {F : Type*} [Field F] {m : ℕ} [NeZero m] {lam : F}
    {g₁₁ g₁₂ g₂₂ : F[X]} {v : Fin (m * 2) → F} (p q : F[X])
    (h0 : X ^ m - C lam ∣ codewordToPoly (qtDeinterleave F m 2 v 0) - p * g₁₁)
    (h1 : X ^ m - C lam ∣ codewordToPoly (qtDeinterleave F m 2 v 1) - (p * g₁₂ + q * g₂₂)) :
    v ∈ qtIndexTwoCode F m lam g₁₁ g₁₂ g₂₂ := by
  let P := X ^ m - C lam
  let mk := Ideal.Quotient.mk (Ideal.span ({P} : Set F[X]))
  rw [mem_qtIndexTwoCode_iff, qtIndexTwoSubmodule_def]
  refine Submodule.mem_span_pair.mpr ⟨mk p, mk q, ?_⟩
  ext j; rw [qtQuotLinearEquiv_apply, constacyclicQuotLinearEquiv_apply]
  fin_cases j
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      mul_zero, add_zero]
    rw [← map_mul]; symm
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr h0)
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [← map_mul, ← map_mul, ← map_add]; symm
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr h1)

/-- Orthogonal-generator criterion for `Submodule.euclideanDual` of `qtIndexTwoCode`: if a vector
`y : Fin (m * 2) → F` (`lam : Fˣ`) is orthogonal to a generating set `S` of
`qtIndexTwoCode F m (lam : F) g₁₁ g₁₂ g₂₂` (or more generally any `D = span F (range B)`), then
`y ∈ D.euclideanDual`. -/
theorem mem_euclideanDual_of_forall_dotProduct_eq_zero {F : Type*} [Field F] {n r : ℕ}
    {D : LinearCode F (Fin n)} (B : Fin r → Fin n → F)
    (hB_mem : ∀ j, B j ∈ D) (hB_li : LinearIndependent F B) (hdim : Module.finrank F D = r)
    {y : Fin n → F} (horth : ∀ j : Fin r, B j ⬝ᵥ y = 0) :
    y ∈ D.euclideanDual := by
  have hspan : Submodule.span F (Set.range B) = D := by
    refine Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr fun _ ⟨j, hj⟩ ↦ hj ▸ hB_mem j) ?_
    rw [finrank_span_eq_card hB_li, Fintype.card_fin, hdim]
  rw [← hspan, Submodule.mem_euclideanDual_span]
  rintro _ ⟨j, rfl⟩; exact horth j

end Certificates

end Papers.arxiv_2504_15231
