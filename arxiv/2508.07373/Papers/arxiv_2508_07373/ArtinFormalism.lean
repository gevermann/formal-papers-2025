module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rusiru Gambheera, Daniel Vallières,
   "Iwasawa theory for branched $\mathbb{Z}_{p}$-towers of finite graphs and Ihara zeta and
   $L$-functions", arXiv:2508.07373, https://arxiv.org/abs/2508.07373v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_07373.ArtinLFunction
public import Papers.arxiv_2508_07373.EquivariantInduction
public import Papers.arxiv_2508_07373.IharaHashimoto
public import Papers.arxiv_2508_07373.TowerCharEval
public import Papers.arxiv_2508_07373.VoltageZakharov

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Induction for $\sigma_V$, the Artin Formalism, and Product Formulas (§5.2–§5.4)

Formalizes Theorem 5.6, Example 5.12, and all
results of §5.4 of Gambheera and Vallières (`arXiv:2508.07373v1`) under standard
Lean axioms on `TauCeti.SerreGraph`:

- `charIdem_subgroupAlgHom_eq_sum`: decomposition
  $e_\psi = \sum_{\varphi|_H = \psi} e_\varphi$ in $K[G]$.
- `useful_for_induction` & `useful_for_induction_poly` (Theorem 5.6):
  $\sigma_{\mathrm{Ind}(V)} = \sigma_V \circ N_{G/H}$.
- `formalism_one` (Theorem 5.13): additivity of $c_V, h_V, L_V$ under direct sums.
- `formalism_two` (Theorem 5.14): induction invariance $c_{\mathrm{Ind}(V)} = c_V$,
  $h_{\mathrm{Ind}(V)} = h_V$, $L_{\mathrm{Ind}(V)} = L_V$.
- `product_form_for_c` (Corollary 5.15): $c_Y(u) = \prod_{\psi \in \widehat{G}} c(u, \psi)$.
- `sum_order` (Lemma 5.17): $\sum_{\psi \in \widehat{G}} r_0(\psi) = \sum_{w \in V_Y} (m_w - 1)$.
- `rh_disguised` (Remark 5.16): $\chi(Y) = |G|\chi(X) - \sum_{\psi \in \widehat{G}} r_0(\psi)$.
- `prod_formula_th` (Corollary 5.18):
  $h_Y(u) = \prod_{\psi \in \widehat{G}} h(u, \psi)$.
- `ex22_artinHChar`, `ex22_artinCChar`, `ex22_idempotent_expansions`, `inflation_failure_ex11`,
  `ex54_c_product_and_rh`, `ex54_h_product`: Example 5.12, failure of the inflation property
  ($h_X(u) \ne h(u, \psi_0)$), and both §5.4 examples.
-/

public section

namespace Papers.arxiv_2508_07373

open scoped BigOperators TensorProduct Polynomial PowerSeries ModulePowerSeries
open TauCeti

/-! ### §1. Idempotent Decomposition and Theorem 5.6 -/

section InductionSigma

/-- Restriction of a character `φ : DualChars K G` to a subgroup `H ≤ G`. -/
def restrictChar {K G : Type*} [Field K] [CommGroup G] (H : Subgroup G)
    (φ : DualChars K G) : DualChars K H :=
  φ.comp H.subtype

@[simp] theorem restrictChar_apply {K G : Type*} [Field K] [CommGroup G] (H : Subgroup G)
    (φ : DualChars K G) (h : H) :
    restrictChar H φ h = φ h.1 := by rfl

theorem charAlgHom_subgroupAlgHom {K G : Type*} [Field K] [CommGroup G] (H : Subgroup G)
    (φ : DualChars K G) (x : MonoidAlgebra K H) :
    charAlgHom φ (subgroupAlgHom K H x) = charAlgHom (restrictChar H φ) x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | single h c =>
    rw [subgroupAlgHom_single, charAlgHom_single, charAlgHom_single]; rfl

/-- Equation `(5.?)`: in $K[G]$, the image of the character idempotent
$e_\psi \in K[H]$ decomposes as
$e_\psi = \sum_{\varphi \in \widehat{G},\, \varphi|_H = \psi} e_\varphi$. -/
theorem charIdem_subgroupAlgHom_eq_sum (K G : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    [CommGroup G] [Fintype G] (H : Subgroup G) [Fintype H]
    [Fintype (DualChars K G)] [DecidableEq (DualChars K H)]
    (ψ : DualChars K H) :
    subgroupAlgHom K H (charIdem K ψ) =
      ∑ φ ∈ Finset.univ.filter (fun φ : DualChars K G ↦ restrictChar H φ = ψ),
        charIdem K φ := by
  classical
  have h1 : ∀ χ : DualChars K G,
      charAlgHom χ (subgroupAlgHom K H (charIdem K ψ)) =
      charAlgHom χ (∑ φ ∈ Finset.univ.filter (fun φ : DualChars K G ↦ restrictChar H φ = ψ),
        charIdem K φ) := fun χ ↦ by
    rw [charAlgHom_subgroupAlgHom, charAlgHom_charIdem, map_sum]
    by_cases hχ : restrictChar H χ = ψ
    · simp only [hχ, ↓reduceIte]
      rw [Finset.sum_eq_single χ]
      · rw [charAlgHom_charIdem]; simp
      · intro φ _ hne; rw [charAlgHom_charIdem]; simp [hne.symm]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ χ, hχ⟩) hnot
    · simp only [hχ, ↓reduceIte]
      exact (Finset.sum_eq_zero fun φ hφ ↦ by
        have hne : χ ≠ φ := fun hEq ↦ hχ (hEq ▸ (Finset.mem_filter.mp hφ).2)
        rw [charAlgHom_charIdem]; simp [hne]).symm
  rw [eq_sum_charIdem (subgroupAlgHom K H (charIdem K ψ)),
    eq_sum_charIdem (∑ φ ∈ Finset.univ.filter (fun φ : DualChars K G ↦ restrictChar H φ = ψ),
      charIdem K φ)]
  exact Finset.sum_congr rfl fun χ _ ↦ by rw [h1 χ]

/-- Decomposition of the principal ideal $K[G] e_\psi$ into the product of character
representations $\prod_{\varphi|_H = \psi} \mathrm{CharRep}\ K\ \varphi$. -/
noncomputable def spanCharIdemEquivPi (K G : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    [CommGroup G] [Fintype G] (H : Subgroup G) [Fintype H]
    [Fintype (DualChars K G)] [DecidableEq (DualChars K H)]
    (ψ : DualChars K H) :
    (Ideal.span {subgroupAlgHom K H (charIdem K ψ)} : Ideal (MonoidAlgebra K G))
      ≃ₗ[MonoidAlgebra K G]
      ((φ : {φ : DualChars K G // restrictChar H φ = ψ}) → CharRep K φ.1) := by
  classical
  let S := Finset.univ.filter (fun φ : DualChars K G ↦ restrictChar H φ = ψ)
  let eψG : MonoidAlgebra K G := subgroupAlgHom K H (charIdem K ψ)
  have heψ : eψG = ∑ φ ∈ S, charIdem K φ := charIdem_subgroupAlgHom_eq_sum K G H ψ
  let fwd : (Ideal.span {eψG} : Ideal (MonoidAlgebra K G)) →ₗ[MonoidAlgebra K G]
      ((φ : {φ : DualChars K G // restrictChar H φ = ψ}) → CharRep K φ.1) :=
    { toFun := fun x φ ↦ ⟨charAlgHom φ.1 x.1⟩
      map_add' := fun x y ↦ funext fun φ ↦ by ext; exact map_add (charAlgHom φ.1) x.1 y.1
      map_smul' := fun r x ↦ funext fun φ ↦ by
        ext; exact map_mul (charAlgHom φ.1) r x.1 }
  let inv : ((φ : {φ : DualChars K G // restrictChar H φ = ψ}) → CharRep K φ.1)
      →ₗ[MonoidAlgebra K G] (Ideal.span {eψG} : Ideal (MonoidAlgebra K G)) :=
    { toFun := fun f ↦
        ⟨∑ φ ∈ S.attach, (f ⟨φ.1, (Finset.mem_filter.mp φ.2).2⟩).val • charIdem K φ.1, by
          refine Ideal.mem_span_singleton.mpr
            ⟨∑ φ ∈ S.attach, (f ⟨φ.1, (Finset.mem_filter.mp φ.2).2⟩).val • charIdem K φ.1, ?_⟩
          rw [mul_comm, heψ, Finset.sum_mul]
          refine Finset.sum_congr rfl fun φ _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_eq_single φ.1]
          · rw [smul_mul_assoc, (isIdempotentElem_charIdem K φ.1).eq]
          · intro χ _ hne
            rw [smul_mul_assoc, charIdem_mul, ite_eq_right (fun h ↦ hne h.symm), smul_zero]
          · intro hnot; exact absurd φ.2 hnot⟩
      map_add' := fun f g ↦ Subtype.ext (by
        rw [Submodule.coe_add]
        change ∑ φ ∈ S.attach, ((f _).val + (g _).val) • charIdem K φ.1 = _
        simp_rw [add_smul, Finset.sum_add_distrib])
      map_smul' := fun r f ↦ Subtype.ext (by
        change ∑ φ ∈ S.attach, (charAlgHom φ.1 r * (f _).val) • charIdem K φ.1 =
          r * ∑ φ ∈ S.attach, (f _).val • charIdem K φ.1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun φ _ ↦ ?_
        rw [mul_comm (charAlgHom φ.1 r), mul_smul, mul_smul_comm,
          mul_charIdem_eq_charAlgHom_smul]) }
  refine LinearEquiv.ofLinearMap fwd inv (LinearMap.ext fun f ↦ funext fun ⟨φ, hφ⟩ ↦ ?_)
    (LinearMap.ext fun x ↦ Subtype.ext ?_)
  · ext
    change charAlgHom φ (∑ χ ∈ S.attach, (f _).val • charIdem K χ.1) = (f ⟨φ, hφ⟩).val
    rw [map_sum, Finset.sum_eq_single ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ⟩⟩]
    · rw [map_smul, charAlgHom_charIdem]; simp
    · intro χ _ hne
      rw [map_smul, charAlgHom_charIdem, ite_eq_right (fun h ↦ hne (Subtype.ext h.symm)),
        smul_eq_mul, mul_zero]
    · intro hnot; exact absurd (Finset.mem_attach _ _) hnot
  · change ∑ φ ∈ S.attach, charAlgHom φ.1 x.1 • charIdem K φ.1 = x.1
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp x.2
    have hx_eψ : x.1 * eψG = x.1 := by
      rw [hr, mul_right_comm, show eψG * eψG = eψG by
        change subgroupAlgHom K H (charIdem K ψ) * subgroupAlgHom K H (charIdem K ψ) = _
        rw [← map_mul, (isIdempotentElem_charIdem K ψ).eq]]
    conv_rhs => rw [← hx_eψ, heψ, Finset.mul_sum]
    rw [← Finset.sum_attach S]
    exact Finset.sum_congr rfl fun φ _ ↦ (mul_charIdem_eq_charAlgHom_smul φ.1 x.1).symm

/-- Multiplicativity of `sigmaMap` on finite products of Artin representations. -/
private theorem sigmaMap_pi {K G ι : Type*} [Field K] [CommGroup G] [Fintype ι]
    (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, FiniteDimensional K (V i)] [∀ i, Module (MonoidAlgebra K G) (V i)]
    [∀ i, IsScalarTower K (MonoidAlgebra K G) (V i)]
    (P : PowerSeries (MonoidAlgebra K G)) :
    sigmaMap K G ((i : ι) → V i) P = ∏ i : ι, sigmaMap K G (V i) P := by
  classical
  have hgen : ∀ (s : Finset ι),
      sigmaMap K G ((i : s) → V i.1) P = ∏ i ∈ s, sigmaMap K G (V i) P := fun s ↦ by
    induction s using Finset.induction with
    | empty =>
      let b0 : Module.Basis (Fin 0) K ((i : (∅ : Finset ι)) → V i.1) :=
        Module.Basis.mk (v := fun i : Fin 0 ↦ Fin.elim0 i)
          (@linearIndependent_empty_type (Fin 0) K ((i : (∅ : Finset ι)) → V i.1)
            (fun i : Fin 0 ↦ Fin.elim0 i) _ _ _ Fin.isEmpty') (by
          intro f _
          have hf : f = 0 := funext fun i ↦ absurd i.2 (Finset.notMem_empty _)
          rw [hf]; exact Submodule.zero_mem _)
      rw [Finset.prod_empty, sigmaMap_apply, ← LinearMap.det_toMatrix (ModulePowerSeries.basis b0),
        Matrix.det_isEmpty]
    | @insert a s ha ih =>
      let e : ((i : (insert a s : Finset ι)) → V i.1) ≃ₗ[MonoidAlgebra K G]
          (V a × ((i : s) → V i.1)) :=
        { toFun := fun f ↦ (f ⟨a, Finset.mem_insert_self a s⟩,
            fun i ↦ f ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
          invFun := fun p i ↦
            if h : i.1 = a then h.symm ▸ p.1
            else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
          left_inv := fun f ↦ funext fun ⟨i, hi⟩ ↦ by
            by_cases h : i = a
            · subst h; simp
            · simp [h]
          right_inv := fun ⟨v, g⟩ ↦ Prod.ext (by simp) (funext fun ⟨i, hi⟩ ↦ by
            have hne : i ≠ a := fun h ↦ ha (h ▸ hi)
            simp [hne])
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      rw [Finset.prod_insert ha, det_up_to_iso e, mult_det, ih]
  let eTop : ((i : ι) → V i) ≃ₗ[MonoidAlgebra K G] ((i : (Finset.univ : Finset ι)) → V i.1) :=
    { toFun := fun f i ↦ f i.1
      invFun := fun f i ↦ f ⟨i, Finset.mem_univ i⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [det_up_to_iso eTop, hgen Finset.univ]

/-- Orthogonality of characters on a quotient `G ⧸ H`: for two characters `φ₁, φ₂ : DualChars K G`
with the same restriction to `H`, the sum over coset representatives `rep : G ⧸ H → G` satisfies
`∑ c, φ₁(rep c) * φ₂(rep c)⁻¹ = [G : H]` if `φ₁ = φ₂` and `0` otherwise. -/
private lemma sum_coset_char_mul_inv {K G : Type*} [Field K] [CharZero K] [CommGroup G] [Finite G]
    (H : Subgroup G) [Fintype (G ⧸ H)] (rep : G ⧸ H → G) (hrep : ∀ c, QuotientGroup.mk (rep c) = c)
    [DecidableEq (DualChars K G)]
    {φ₁ φ₂ : DualChars K G} (hres : restrictChar H φ₁ = restrictChar H φ₂) :
    (∑ c : G ⧸ H, ((φ₁ (rep c) : K) * ((φ₂ (rep c) : K)⁻¹))) =
      if φ₁ = φ₂ then (Fintype.card (G ⧸ H) : K) else 0 := by
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite H
  have hquot : ∀ c : G ⧸ H, ∀ h : H,
      (φ₁ (rep c * h.1) : K) * (φ₂ (rep c * h.1) : K)⁻¹ =
        (φ₁ (rep c) : K) * (φ₂ (rep c) : K)⁻¹ := fun c h ↦ by
    have hh : (φ₁ h.1 : K) = (φ₂ h.1 : K) :=
      congrArg Units.val (DFunLike.congr_fun hres h)
    have hne : (φ₂ h.1 : K) ≠ 0 := (φ₂ h.1).ne_zero
    simp only [map_mul, Units.val_mul, mul_inv, hh]
    rw [mul_assoc, mul_left_comm (φ₂ h.1 : K), mul_inv_cancel₀ hne, mul_one]
  let e : (G ⧸ H) × H ≃ G :=
    { toFun := fun p ↦ rep p.1 * p.2.1
      invFun := fun g ↦ (QuotientGroup.mk g,
        ⟨(rep (QuotientGroup.mk g))⁻¹ * g, by
          rw [← QuotientGroup.eq, hrep]⟩)
      left_inv := fun ⟨c, h⟩ ↦ by
        have hmk : QuotientGroup.mk (rep c * h.1) = c :=
          (QuotientGroup.eq.mpr (by simp [H.inv_mem h.2])).trans (hrep c)
        exact Prod.ext hmk (Subtype.ext (by simp [hmk]))
      right_inv := fun g ↦ mul_inv_cancel_left _ _ }
  have hsumG : (∑ g : G, (φ₁ g : K) * (φ₂ g : K)⁻¹) =
      (Fintype.card H : K) * ∑ c : G ⧸ H, (φ₁ (rep c) : K) * (φ₂ (rep c) : K)⁻¹ := by
    rw [Fintype.sum_equiv e.symm (fun g ↦ (φ₁ g : K) * (φ₂ g : K)⁻¹)
      (fun p ↦ (φ₁ (rep p.1 * p.2.1) : K) * (φ₂ (rep p.1 * p.2.1) : K)⁻¹)
      (fun g ↦ by simp [e]),
      Fintype.sum_prod_type_right]
    simp_rw [hquot, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcardH_ne : (Fintype.card H : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcardG_ne : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hortho := sum_char_mul_inv (K := K) (G := G) φ₁ φ₂
  have hinv_eq : (∑ σ : G, (φ₁ σ : K) * (φ₂ σ⁻¹ : K)) =
      ∑ σ : G, (φ₁ σ : K) * (φ₂ σ : K)⁻¹ :=
    Finset.sum_congr rfl fun σ _ ↦ by rw [map_inv, Units.val_inv_eq_inv_val]
  rw [hinv_eq, hsumG] at hortho
  have hcardG : (Fintype.card G : K) = (Fintype.card H : K) * (Fintype.card (G ⧸ H) : K) := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup H
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h1
    exact_mod_cast (by rw [h1, mul_comm] : Fintype.card G = Fintype.card H * Fintype.card (G ⧸ H))
  have hortho' := congrArg ((Fintype.card G : K) * ·) hortho
  rw [← mul_assoc, mul_inv_cancel₀ hcardG_ne, one_mul] at hortho'
  split_ifs with heq
  · subst heq
    simp only [↓reduceIte, mul_one] at hortho'
    rw [hcardG] at hortho'
    exact mul_left_cancel₀ hcardH_ne hortho'
  · simp only [heq, ↓reduceIte, mul_zero] at hortho'
    exact (mul_eq_zero.mp hortho').resolve_left hcardH_ne

/-- Exact count of characters extending `ψ : DualChars K H` to `G`:
`|{φ : DualChars K G | φ|_H = ψ}| = [G : H]`. -/
private lemma card_restrictChar_fiber (K G : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    [CommGroup G] [Finite G] (H : Subgroup G) [Fintype (G ⧸ H)]
    [Fintype (DualChars K G)] [DecidableEq (DualChars K H)] (ψ : DualChars K H) :
    (Finset.univ.filter (fun φ : DualChars K G ↦ restrictChar H φ = ψ)).card =
      Fintype.card (G ⧸ H) := by
  classical
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite H
  have heq := charIdem_subgroupAlgHom_eq_sum K G H ψ
  let coeff1 : MonoidAlgebra K G →ₗ[K] K :=
    (Finsupp.lapply (1 : G)).comp (MonoidAlgebra.coeffLinearEquiv K).toLinearMap
  have hcoeff1_single : ∀ (g : G) (c : K),
      coeff1 (MonoidAlgebra.single g c) = if g = 1 then c else 0 := fun g c ↦ by
    simp [coeff1, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  have h1 := congrArg coeff1 heq
  have hL : coeff1 (subgroupAlgHom K H (charIdem K ψ)) = (Fintype.card H : K)⁻¹ := by
    rw [charIdem_eq_sum, map_smul, map_sum, map_smul, map_sum, Finset.sum_eq_single (1 : H)]
    · rw [inv_one, map_one, Units.val_one, one_smul, MonoidAlgebra.of_apply,
        subgroupAlgHom_single, OneMemClass.coe_one, hcoeff1_single,
        ite_eq_left_iff.mpr (by simp), smul_eq_mul, mul_one]
    · intro h _ hne
      rw [map_smul, map_smul, MonoidAlgebra.of_apply, subgroupAlgHom_single, hcoeff1_single]
      simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hR : coeff1 (∑ φ ∈ Finset.univ.filter (fun φ : DualChars K G ↦ restrictChar H φ = ψ),
        charIdem K φ) =
      ((Finset.univ.filter (fun φ : DualChars K G ↦ restrictChar H φ = ψ)).card : K) *
        (Fintype.card G : K)⁻¹ := by
    rw [map_sum]
    have hterm : ∀ φ : DualChars K G, coeff1 (charIdem K φ) = (Fintype.card G : K)⁻¹ := fun φ ↦ by
      rw [charIdem_eq_sum, map_smul, map_sum, Finset.sum_eq_single (1 : G)]
      · rw [inv_one, map_one, Units.val_one, one_smul, MonoidAlgebra.of_apply,
          hcoeff1_single, ite_eq_left_iff.mpr (by simp), smul_eq_mul, mul_one]
      · intro g _ hne
        rw [map_smul, MonoidAlgebra.of_apply, hcoeff1_single]
        simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    simp_rw [hterm, Finset.sum_const, nsmul_eq_mul]
  rw [hL, hR] at h1
  have hcardG_ne : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcardH_ne : (Fintype.card H : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmul : ((Finset.univ.filter (fun φ : DualChars K G ↦ restrictChar H φ = ψ)).card : K) =
      (Fintype.card (G ⧸ H) : K) := by
    have hcardG : (Fintype.card G : K) = (Fintype.card (G ⧸ H) : K) * (Fintype.card H : K) := by
      have hsub := Subgroup.card_eq_card_quotient_mul_card_subgroup H
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hsub
      exact_mod_cast hsub
    have h2 := congrArg (· * (Fintype.card G : K)) h1
    rw [mul_assoc, inv_mul_cancel₀ hcardG_ne, mul_one, hcardG, ← mul_assoc,
      mul_comm (Fintype.card H : K)⁻¹ (Fintype.card (G ⧸ H) : K), mul_assoc,
      inv_mul_cancel₀ hcardH_ne, mul_one] at h2
    exact h2.symm
  exact Nat.cast_injective hmul

/-- Character-evaluation formula for the relative norm `relNormSeries`:
$\psi(N_{G/H}(P)) = \prod_{\varphi|_H = \psi} \varphi(P)$. -/
theorem map_charAlgHom_relNormSeries (K G : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    [CommGroup G] [Finite G] (H : Subgroup G)
    [Fintype (DualChars K G)] [DecidableEq (DualChars K H)]
    (ψ : DualChars K H) (P : PowerSeries (MonoidAlgebra K G)) :
    PowerSeries.map (charAlgHom ψ).toRingHom (relNormSeries K G H P) =
      ∏ φ ∈ Finset.univ.filter (fun φ : DualChars K G ↦ restrictChar H φ = ψ),
        PowerSeries.map (charAlgHom φ).toRingHom P := by
  classical
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite H
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  let S := Finset.univ.filter (fun φ : DualChars K G ↦ restrictChar H φ = ψ)
  let rep : G ⧸ H → G := fun c ↦ Quotient.out c
  have hrep : ∀ c : G ⧸ H, QuotientGroup.mk (rep c) = c := fun c ↦ Quotient.out_eq c
  let bRep := powerSeriesBasis (subgroupCosetBasis K G H)
  let M : Matrix (G ⧸ H) (G ⧸ H) (PowerSeries (MonoidAlgebra K H)) :=
    LinearMap.toMatrix bRep bRep
      (Algebra.lmul (PowerSeries (MonoidAlgebra K H)) (PowerSeries (MonoidAlgebra K G)) P)
  have hdet_eq : relNormSeries K G H P = M.det := by
    rw [relNormSeries_def, ← LinearMap.det_toMatrix bRep]
  let fψ : PowerSeries (MonoidAlgebra K H) →+* PowerSeries K :=
    PowerSeries.map (charAlgHom ψ).toRingHom
  have hmap_det : fψ (relNormSeries K G H P) = (M.map fψ).det := by
    rw [hdet_eq, RingHom.map_det]; rfl
  have hcard : Fintype.card {φ : DualChars K G // restrictChar H φ = ψ} =
      Fintype.card (G ⧸ H) := by
    rw [Fintype.card_subtype]
    exact card_restrictChar_fiber K G H ψ
  let e : {φ : DualChars K G // restrictChar H φ = ψ} ≃ G ⧸ H := Fintype.equivOfCardEq hcard
  let U : Matrix {φ : DualChars K G // restrictChar H φ = ψ} (G ⧸ H) (PowerSeries K) :=
    Matrix.of fun φ c ↦ PowerSeries.C (φ.1 (rep c) : K)
  let V : Matrix (G ⧸ H) {φ : DualChars K G // restrictChar H φ = ψ} (PowerSeries K) :=
    Matrix.of fun c φ ↦ PowerSeries.C ((Fintype.card (G ⧸ H) : K)⁻¹ * (φ.1 (rep c) : K)⁻¹)
  have hUV : U * V = 1 := by
    refine Matrix.ext fun φ₁ φ₂ ↦ ?_
    simp only [Matrix.mul_apply, U, V, Matrix.of_apply, ← map_mul, ← map_sum]
    have hmul_c : (∑ c : G ⧸ H, (φ₁.1 (rep c) : K) *
        ((Fintype.card (G ⧸ H) : K)⁻¹ * (φ₂.1 (rep c) : K)⁻¹)) =
        (Fintype.card (G ⧸ H) : K)⁻¹ *
          ∑ c : G ⧸ H, (φ₁.1 (rep c) : K) * (φ₂.1 (rep c) : K)⁻¹ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ by ring
    rw [hmul_c, sum_coset_char_mul_inv H rep hrep (φ₁.2.trans φ₂.2.symm)]
    have hne : (Fintype.card (G ⧸ H) : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    by_cases h : φ₁ = φ₂
    · subst h; simp [Matrix.one_apply_eq, hne]
    · have hval : φ₁.1 ≠ φ₂.1 := fun heq ↦ h (Subtype.ext heq)
      simp [Matrix.one_apply_ne h, hval]
  let D : Matrix {φ : DualChars K G // restrictChar H φ = ψ}
      {φ : DualChars K G // restrictChar H φ = ψ} (PowerSeries K) :=
    Matrix.diagonal fun φ ↦ PowerSeries.map (charAlgHom φ.1).toRingHom P
  have hUM : U * (M.map fψ) = D * U := by
    refine Matrix.ext fun φ c ↦ ?_
    rw [Matrix.diagonal_mul]
    simp only [Matrix.mul_apply, U, Matrix.of_apply, Matrix.map_apply]
    have hlin : P * bRep c = ∑ c' : G ⧸ H, M c' c • bRep c' := by
      have h1 := LinearMap.toMatrix_apply bRep bRep
        (Algebra.lmul (PowerSeries (MonoidAlgebra K H)) (PowerSeries (MonoidAlgebra K G)) P)
      conv_lhs =>
        change (Algebra.lmul (PowerSeries (MonoidAlgebra K H))
          (PowerSeries (MonoidAlgebra K G)) P) (bRep c)
        rw [← bRep.sum_repr ((Algebra.lmul (PowerSeries (MonoidAlgebra K H))
          (PowerSeries (MonoidAlgebra K G)) P) (bRep c))]
      exact Finset.sum_congr rfl fun c' _ ↦ by rw [← h1]
    have hmap := congrArg (PowerSeries.map (charAlgHom φ.1).toRingHom) hlin
    rw [map_mul, map_sum] at hmap
    have hbRep_apply : ∀ c' : G ⧸ H,
        PowerSeries.map (charAlgHom φ.1).toRingHom (bRep c') =
          PowerSeries.C (φ.1 (rep c') : K) := by
      intro c'
      simp only [bRep, powerSeriesBasis_apply, PowerSeries.map_C, subgroupCosetBasis_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, charAlgHom_single, one_mul, rep]
    have hsmul_apply : ∀ (r : PowerSeries (MonoidAlgebra K H))
        (x : PowerSeries (MonoidAlgebra K G)),
        PowerSeries.map (charAlgHom φ.1).toRingHom (r • x) =
          fψ r * PowerSeries.map (charAlgHom φ.1).toRingHom x := fun r x ↦ by
      change PowerSeries.map (charAlgHom φ.1).toRingHom
        (PowerSeries.map (subgroupAlgHom K H).toRingHom r * x) = _
      rw [map_mul]
      congr 1
      ext n
      simp only [PowerSeries.coeff_map, fψ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [charAlgHom_subgroupAlgHom, φ.2]
    rw [hbRep_apply c] at hmap
    simp_rw [hsmul_apply, hbRep_apply] at hmap
    calc ∑ c' : G ⧸ H, PowerSeries.C (φ.1 (rep c') : K) * fψ (M c' c)
      _ = ∑ c' : G ⧸ H, fψ (M c' c) * PowerSeries.C (φ.1 (rep c') : K) :=
          Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ = PowerSeries.map (charAlgHom φ.1).toRingHom P * PowerSeries.C (φ.1 (rep c) : K) :=
          hmap.symm
  let U' : Matrix (G ⧸ H) (G ⧸ H) (PowerSeries K) := U.submatrix e.symm id
  let V' : Matrix (G ⧸ H) (G ⧸ H) (PowerSeries K) := V.submatrix id e.symm
  let D' : Matrix (G ⧸ H) (G ⧸ H) (PowerSeries K) := D.submatrix e.symm e.symm
  have hU'V' : U' * V' = 1 := by
    refine Matrix.ext fun c₁ c₂ ↦ ?_
    have h := congrFun (congrFun hUV (e.symm c₁)) (e.symm c₂)
    simp only [U', V', Matrix.mul_apply, Matrix.submatrix_apply, id_eq] at h ⊢
    rw [h]
    by_cases hc : c₁ = c₂
    · subst hc; simp [Matrix.one_apply_eq]
    · simp [Matrix.one_apply_ne hc, Matrix.one_apply_ne (e.symm.injective.ne hc)]
  have hU'M : U' * (M.map fψ) = D' * U' := by
    refine Matrix.ext fun c₁ c₂ ↦ ?_
    have h := congrFun (congrFun hUM (e.symm c₁)) c₂
    simp only [U', D', Matrix.mul_apply, Matrix.submatrix_apply, id_eq] at h ⊢
    rw [h]
    exact Fintype.sum_equiv e (fun j ↦ D (e.symm c₁) j * U j c₂)
      (fun j ↦ D (e.symm c₁) (e.symm j) * U (e.symm j) c₂) fun _ ↦ by simp
  have hdetU'V' : U'.det * V'.det = 1 := by rw [← Matrix.det_mul, hU'V', Matrix.det_one]
  have hdet_mul : U'.det * (M.map fψ).det = D'.det * U'.det := by
    rw [← Matrix.det_mul, hU'M, Matrix.det_mul]
  have hdet_eq' : (M.map fψ).det = D'.det := by
    have h1 := congrArg (· * V'.det) hdet_mul
    rw [mul_right_comm, hdetU'V', one_mul, mul_assoc, hdetU'V', mul_one] at h1
    exact h1
  have hdet_D' : D'.det = ∏ φ ∈ S, PowerSeries.map (charAlgHom φ).toRingHom P := by
    rw [Matrix.det_submatrix_equiv_self e.symm, Matrix.det_diagonal]
    exact (Finset.prod_subtype S (p := fun φ ↦ restrictChar H φ = ψ) (fun φ ↦ by simp [S])
      (fun φ ↦ PowerSeries.map (charAlgHom φ).toRingHom P)).symm
  rw [hmap_det, hdet_eq', hdet_D']

/-- Theorem 5.6 for a 1-dimensional representation
`V = CharRep K ψ`. -/
private theorem useful_for_induction_charRep (K G : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    [CommGroup G] [Finite G] (H : Subgroup G)
    (ψ : DualChars K H) (P : PowerSeries (MonoidAlgebra K G)) :
    sigmaMap K G (IndModule K G H (CharRep K ψ)) P =
      sigmaMap K H (CharRep K ψ) (relNormSeries K G H P) := by
  classical
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite H
  let e1 := indModuleCharRepEquiv K G H ψ
  let e2 := spanCharIdemEquivPi K G H ψ
  rw [det_up_to_iso (e1.trans e2), sigmaMap_pi, sigma_irr_charRep,
    map_charAlgHom_relNormSeries K G H ψ P]
  simp_rw [sigma_irr_charRep]
  exact (Finset.prod_subtype (Finset.univ.filter fun φ : DualChars K G ↦ restrictChar H φ = ψ)
    (fun _ ↦ by simp) (fun φ ↦ PowerSeries.map (charAlgHom φ).toRingHom P)).symm

/-- Semisimple splitting of a finite-dimensional `K[H]`-module of positive dimension into a
simple module and a complement (Maschke's theorem). -/
private lemma exists_simple_prod_equiv {K H : Type*} [Field K] [CharZero K] [CommGroup H]
    [Finite H] (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module (MonoidAlgebra K H) V] [IsScalarTower K (MonoidAlgebra K H) V]
    (hpos : 0 < Module.finrank K V) :
    ∃ (S W : Submodule (MonoidAlgebra K H) V),
      IsSimpleModule (MonoidAlgebra K H) S ∧
      Nonempty (V ≃ₗ[MonoidAlgebra K H] (S × W)) ∧
      Module.finrank K W < Module.finrank K V := by
  classical
  have _ : IsSemisimpleRing (MonoidAlgebra K H) := isSemisimpleRing_monoidAlgebra K H
  have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos hpos
  let P : ℕ → Prop := fun d ↦
    ∃ M : Submodule (MonoidAlgebra K H) V, M ≠ ⊥ ∧ Module.finrank K M = d
  have hPex : ∃ d, P d := ⟨Module.finrank K V, ⊤, top_ne_bot, finrank_top K V⟩
  obtain ⟨S, hS_ne, hS_dim⟩ := Nat.find_spec hPex
  have hS_simple : IsSimpleModule (MonoidAlgebra K H) S := by
    refine isSimpleModule_iff_isAtom.mpr ⟨hS_ne, fun N hN ↦ by
      by_contra hN_ne
      have hlt_sub : N.restrictScalars K < S.restrictScalars K :=
        lt_iff_le_not_ge.mpr ⟨hN.le, hN.not_ge⟩
      have hlt : Module.finrank K N < Nat.find hPex := by
        rw [← hS_dim]
        exact Submodule.finrank_lt_finrank_of_lt hlt_sub
      exact Nat.find_min hPex hlt ⟨N, hN_ne, rfl⟩⟩
  obtain ⟨W, hSW⟩ := ComplementedLattice.exists_isCompl S
  have heq : Nonempty (V ≃ₗ[MonoidAlgebra K H] (S × W)) :=
    ⟨(Submodule.prodEquivOfIsCompl S W hSW).symm⟩
  have _ : FiniteDimensional K S :=
    Module.Finite.of_injective (S.subtype.restrictScalars K) S.injective_subtype
  have _ : FiniteDimensional K W :=
    Module.Finite.of_injective (W.subtype.restrictScalars K) W.injective_subtype
  have hS_pos : 0 < Module.finrank K S :=
    Module.finrank_pos (h := Submodule.nontrivial_iff_ne_bot.mpr hS_ne)
  have hsum : Module.finrank K S + Module.finrank K W = Module.finrank K V := by
    have hlin := (Submodule.prodEquivOfIsCompl S W hSW).restrictScalars K
    rw [← LinearEquiv.finrank_eq hlin, Module.finrank_prod]
  exact ⟨S, W, hS_simple, heq, by omega⟩

/-- Theorem 5.6: for any subgroup `H ≤ G`, finite-dimensional
`K[H]`-module `V` (over an algebraically closed field `K` of characteristic `0`), and
`P ∈ K[G]⟦u⟧`, we have $\sigma_{\mathrm{Ind}(V)}(P) = \sigma_V(N_{G/H}(P))$. -/
theorem useful_for_induction (K G : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    [CommGroup G] [Finite G] (H : Subgroup G)
    (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module (MonoidAlgebra K H) V] [IsScalarTower K (MonoidAlgebra K H) V]
    (P : PowerSeries (MonoidAlgebra K G)) :
    sigmaMap K G (IndModule K G H V) P = sigmaMap K H V (relNormSeries K G H P) := by
  classical
  have hstrong : ∀ d : ℕ, ∀ (V : Type _) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      [Module (MonoidAlgebra K H) V] [IsScalarTower K (MonoidAlgebra K H) V],
      Module.finrank K V = d →
      sigmaMap K G (IndModule K G H V) P = sigmaMap K H V (relNormSeries K G H P) := fun d ↦ by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro V _ _ _ _ _ hd
      rcases Nat.eq_zero_or_pos d with rfl | hpos
      · have hsubV : Subsingleton V := ⟨fun x y ↦ by_contra fun hne ↦ by
          have : Nontrivial V := ⟨⟨x, y, hne⟩⟩
          have : 0 < Module.finrank K V := Module.finrank_pos
          omega⟩
        have hsubInd : Subsingleton (IndModule K G H V) := by
          refine ⟨fun x y ↦ ?_⟩
          have hz : ∀ z : IndModule K G H V, z = 0 := fun z ↦ by
            induction z using TensorProduct.inductionOn with
            | tmul r v => rw [Subsingleton.elim v 0, TensorProduct.tmul_zero]
            | add x y hx hy => rw [hx, hy, add_zero]
          rw [hz x, hz y]
        let bV : Module.Basis (Fin 0) K V :=
          Module.Basis.mk (v := fun i : Fin 0 ↦ Fin.elim0 i)
            (@linearIndependent_empty_type (Fin 0) K V (fun i : Fin 0 ↦ Fin.elim0 i)
              _ _ _ Fin.isEmpty') (by
            intro v _; rw [Subsingleton.elim v 0]
            exact Submodule.zero_mem _)
        let bInd : Module.Basis (Fin 0) K (IndModule K G H V) :=
          Module.Basis.mk (v := fun i : Fin 0 ↦ Fin.elim0 i)
            (@linearIndependent_empty_type (Fin 0) K (IndModule K G H V)
              (fun i : Fin 0 ↦ Fin.elim0 i) _ _ _ Fin.isEmpty') (by
            intro v _; rw [Subsingleton.elim v 0]
            exact Submodule.zero_mem _)
        rw [sigmaMap_apply, sigmaMap_apply,
          ← LinearMap.det_toMatrix (ModulePowerSeries.basis bInd),
          ← LinearMap.det_toMatrix (ModulePowerSeries.basis bV),
          Matrix.det_isEmpty, Matrix.det_isEmpty]
      · obtain ⟨S, W, hS_simple, ⟨eSW⟩, hWlt⟩ :=
          exists_simple_prod_equiv (H := H) V (hd.symm ▸ hpos)
        have _ : FiniteDimensional K S :=
          Module.Finite.of_injective (S.subtype.restrictScalars K) S.injective_subtype
        have _ : FiniteDimensional K W :=
          Module.Finite.of_injective (W.subtype.restrictScalars K) W.injective_subtype
        obtain ⟨ψ, ⟨eS⟩, _⟩ := existsUnique_charRep_equiv_of_isSimpleModule (K := K) (G := H) S
        let eV : V ≃ₗ[MonoidAlgebra K H] (CharRep K ψ × W) :=
          eSW.trans (eS.prodCongr (LinearEquiv.refl _ _))
        let eInd : IndModule K G H V ≃ₗ[MonoidAlgebra K G]
            (IndModule K G H (CharRep K ψ) × IndModule K G H W) :=
          (TensorProduct.AlgebraTensorModule.congr
            (LinearEquiv.refl (MonoidAlgebra K G) (MonoidAlgebra K G)) eV).trans
            (indModuleProdEquiv K G H (CharRep K ψ) W)
        rw [det_up_to_iso eInd, mult_det,
          useful_for_induction_charRep K G H ψ P,
          ih (Module.finrank K W) (hd ▸ hWlt) W rfl,
          det_up_to_iso eV, mult_det]
  exact hstrong (Module.finrank K V) V rfl

/-- Polynomial version of Theorem 5.6:
$\sigma_{\mathrm{Ind}(V)}(P) = \sigma_V(N_{G/H}(P))$ for $P \in K[G][u]$. -/
theorem useful_for_induction_poly (K G : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    [CommGroup G] [Finite G] (H : Subgroup G)
    (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module (MonoidAlgebra K H) V] [IsScalarTower K (MonoidAlgebra K H) V]
    (P : Polynomial (MonoidAlgebra K G)) :
    sigmaPolyMap K G (IndModule K G H V) P = sigmaPolyMap K H V (relNormPoly K G H P) := by
  apply Polynomial.coe_injective (R := K)
  rw [← sigmaMap_coe_poly, ← sigmaMap_coe_poly, useful_for_induction K G H V (P : PowerSeries _),
    relNormSeries_coe_poly]

end InductionSigma

/-! ### §2. The Artin Formalism (Theorems 5.13–5.14, Corollaries 5.15 & 5.18, Lemma 5.17) -/

section ArtinFormalismCore

/-- Theorem 5.13: additivity of $c_V(u)$, $h_V(u)$, and $L_V(u)$
under direct sums of Artin representations $V_1 \oplus V_2$. -/
theorem formalism_one (K G : Type*) [Field K] [CharZero K] [CommGroup G] [Fintype G]
    (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y]
    [Finite Y.V] [Fintype Y.E]
    (V₁ V₂ : Type*) [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [Module (MonoidAlgebra K G) V₁] [IsScalarTower K (MonoidAlgebra K G) V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    [Module (MonoidAlgebra K G) V₂] [IsScalarTower K (MonoidAlgebra K G) V₂] :
    artinCFactor K G Y (V₁ × V₂) = artinCFactor K G Y V₁ * artinCFactor K G Y V₂ ∧
      artinHPoly K G Y (V₁ × V₂) = artinHPoly K G Y V₁ * artinHPoly K G Y V₂ ∧
      iharaLFunction K G Y (V₁ × V₂) = iharaLFunction K G Y V₁ * iharaLFunction K G Y V₂ :=
  ⟨by rw [artinCFactor_def, artinCFactor_def, artinCFactor_def, mult_det],
   by rw [artinHPoly_def, artinHPoly_def, artinHPoly_def, sigmaPolyMap_prod],
   by rw [iharaLFunction_def, iharaLFunction_def, iharaLFunction_def, mult_det]⟩

/-- Theorem 5.14: induction invariance of $c_V(u)$, $h_V(u)$, and
$L_V(u)$ for any subgroup $H \le G$ and Artin representation $V$ of $H$. -/
theorem formalism_two (K G : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    [CommGroup G] [Fintype G] (H : Subgroup G) [Fintype H]
    (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y]
    [ActsWithoutInversion G Y] [Finite Y.V] [Fintype Y.E]
    (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module (MonoidAlgebra K H) V] [IsScalarTower K (MonoidAlgebra K H) V] :
    artinCFactor K G Y (IndModule K G H V) = artinCFactor K H Y V ∧
      artinHPoly K G Y (IndModule K G H V) = artinHPoly K H Y V ∧
      iharaLFunction K G Y (IndModule K G H V) = iharaLFunction K H Y V := by
  have hind := ind_really K G H Y
  refine ⟨?_, ?_, ?_⟩
  · rw [artinCFactor_def, artinCFactor_def, useful_for_induction, hind.1]
  · rw [artinHPoly_def, artinHPoly_def, useful_for_induction_poly, hind.2.1]
  · rw [iharaLFunction_def, iharaLFunction_def, useful_for_induction, hind.2.2]

/-- Canonical graph isomorphism `quotientGraph (⊥ : Subgroup G) Y ≃ Y`. -/
private def quotientBotGraphIso {G : Type*} [CommGroup G] (Y : SerreGraph)
    [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y]
    [ActsWithoutInversion G Y] :
    have _ : ActsWithoutInversion (⊥ : Subgroup G) Y :=
      ⟨fun h e ↦ SerreGraph.HasNoInversions.no_inversion h.1 e⟩
    (quotientGraph (⊥ : Subgroup G) Y).Iso Y :=
  let _ : ActsWithoutInversion (⊥ : Subgroup G) Y :=
    ⟨fun h e ↦ SerreGraph.HasNoInversions.no_inversion h.1 e⟩
  { equivV :=
      { toFun := fun q ↦ Quotient.liftOn' q id fun _ _ ⟨h, hh⟩ ↦ by
          dsimp only at hh; rw [Subsingleton.elim h 1, one_smul] at hh; exact hh.symm
        invFun := fun v ↦ Quotient.mk (MulAction.orbitRel (⊥ : Subgroup G) Y.V) v
        left_inv := fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    equivE :=
      { toFun := fun q ↦ Quotient.liftOn' q id fun _ _ ⟨h, hh⟩ ↦ by
          dsimp only at hh; rw [Subsingleton.elim h 1, one_smul] at hh; exact hh.symm
        invFun := fun e ↦ Quotient.mk (MulAction.orbitRel (⊥ : Subgroup G) Y.E) e
        left_inv := fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    map_src := fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl
    map_rev := fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl }

/-- Base identification at the trivial subgroup `⊥ ≤ G`: `artinCChar K (⊥ : Subgroup G) Y 1`
equals `c_Y(u)` cast from `ℚ⟦u⟧` to `K⟦u⟧`. -/
private theorem artinCChar_bot_eq_iharaCFactor (K G : Type*) [Field K] [CharZero K]
    [CommGroup G] [Finite G] (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E]
    [IsSerreGraphAction G Y] [ActsWithoutInversion G Y] [Finite Y.V] [Finite Y.E] :
    let _ := Fintype.ofFinite (⊥ : Subgroup G)
    artinCChar K (⊥ : Subgroup G) Y 1 = PowerSeries.map (Rat.castHom K) (iharaCFactor Y) := by
  classical
  dsimp only
  let _ := Fintype.ofFinite (⊥ : Subgroup G)
  have : ActsWithoutInversion (⊥ : Subgroup G) Y :=
    ⟨fun h e ↦ SerreGraph.HasNoInversions.no_inversion h.1 e⟩
  have : ActsFreelyOnDarts (⊥ : Subgroup G) Y :=
    ⟨fun {h _} _ ↦ Subsingleton.elim h 1⟩
  have _ : Finite (quotientGraph (⊥ : Subgroup G) Y).V := Quotient.finite _
  have _ : Finite (quotientGraph (⊥ : Subgroup G) Y).E := Quotient.finite _
  have heul : artinEulerChar K (⊥ : Subgroup G) Y
      (CharRep K (1 : DualChars K (⊥ : Subgroup G))) = eulerChar Y := by
    rw [art_eul_char_charRep_free K (⊥ : Subgroup G) Y 1]
    have hr0 : ramifiedOrbitCount (T := Y.V) (1 : DualChars K (⊥ : Subgroup G)) = 0 := by
      rw [ramifiedOrbitCount_def]
      have hemp : IsEmpty {s : MulAction.orbitRel.Quotient (⊥ : Subgroup G) Y.V //
          ¬ (orbitStabilizer (⊥ : Subgroup G) s ≤ (1 : DualChars K (⊥ : Subgroup G)).ker)} :=
        ⟨fun ⟨_, hs⟩ ↦ hs fun h _ ↦ MonoidHom.mem_ker.mpr (by rw [Subsingleton.elim h 1]; simp)⟩
      exact Nat.card_eq_zero.mpr (Or.inl hemp)
    rw [hr0, Nat.cast_zero, sub_zero]
    exact serreGraphIso_eulerChar_eq (quotientBotGraphIso Y)
  rw [art_c_char, heul, iharaCFactor_def]
  let φ : (PowerSeries ℚ)ˣ →* (PowerSeries K)ˣ :=
    Units.map (PowerSeries.map (Rat.castHom K)).toMonoidHom
  have hφ : φ oneSubXSqUnit = oneSubXSqSeriesUnit K := by
    apply Units.ext
    change PowerSeries.map (Rat.castHom K) (oneSubXSqUnit : PowerSeries ℚ) =
      (oneSubXSqSeriesUnit K : PowerSeries K)
    simp
  have hz := congrArg Units.val (map_zpow φ oneSubXSqUnit (-eulerChar Y))
  rw [hφ] at hz
  exact hz.symm

/-- Base identification at the trivial subgroup `⊥ ≤ G`: `artinHChar K (⊥ : Subgroup G) Y 1`
equals `h_Y(u)` cast from `ℤ[u]` to `K[u]`. -/
private theorem artinHChar_bot_eq_iharaHPoly (K G : Type*) [Field K] [CharZero K]
    [CommGroup G] [Finite G] (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E]
    [IsSerreGraphAction G Y] [ActsWithoutInversion G Y] [Fintype Y.V] [Fintype Y.E]
    [DecidableEq Y.V] :
    let _ := Fintype.ofFinite (⊥ : Subgroup G)
    artinHChar K (⊥ : Subgroup G) Y 1 = (iharaHPoly Y).map (Int.castRingHom K) := by
  classical
  dsimp only
  let _ := Fintype.ofFinite (⊥ : Subgroup G)
  have : ActsWithoutInversion (⊥ : Subgroup G) Y :=
    ⟨fun h e ↦ SerreGraph.HasNoInversions.no_inversion h.1 e⟩
  have : ActsFreelyOnDarts (⊥ : Subgroup G) Y :=
    ⟨fun {h _} _ ↦ Subsingleton.elim h 1⟩
  let iso := quotientBotGraphIso (G := G) Y
  let _ : Fintype (quotientGraph (⊥ : Subgroup G) Y).V := Fintype.ofEquiv Y.V iso.equivV.symm
  let _ : Fintype (quotientGraph (⊥ : Subgroup G) Y).E := Fintype.ofEquiv Y.E iso.equivE.symm
  have hrep : ∀ v : (quotientGraph (⊥ : Subgroup G) Y).V,
      Quotient.mk (MulAction.orbitRel (⊥ : Subgroup G) Y.V) (iso.equivV v) = v := fun v ↦
    Quotient.inductionOn' v fun _ ↦ rfl
  have hpoly := order_of_van_poly (K := K) (G := (⊥ : Subgroup G)) Y iso.equivV hrep
  dsimp only at hpoly
  have hC1 : (Matrix.diagonal fun v : (quotientGraph (⊥ : Subgroup G) Y).V ↦
      (Nat.card (MulAction.stabilizer (⊥ : Subgroup G) (iso.equivV v)) : K)) = 1 := by
    refine Matrix.ext fun v₁ v₂ ↦ ?_
    by_cases h : v₁ = v₂
    · subst h
      have hcard : Nat.card (MulAction.stabilizer (⊥ : Subgroup G) (iso.equivV v₁)) = 1 :=
        Nat.card_unique
      rw [Matrix.one_apply_eq, Matrix.diagonal_apply_eq, hcard, Nat.cast_one]
    · simp [Matrix.one_apply_ne h, h]
  rw [hC1, mul_one, mul_one] at hpoly
  rw [hpoly, ← Matrix.det_submatrix_equiv_self iso.equivV.symm, iharaHPoly_def,
    ← Polynomial.coe_mapRingHom, RingHom.map_det]
  congr 1
  have hAdj : (adjMatrix (quotientGraph (⊥ : Subgroup G) Y) K).submatrix
      iso.equivV.symm iso.equivV.symm = adjMatrix Y K := by
    refine Matrix.ext fun v₁ v₂ ↦ ?_
    rw [Matrix.submatrix_apply, adjMatrix_apply, adjMatrix_apply]; congr 1
    refine Finset.card_bij (fun s _ ↦ iso.equivE s) ?_ (fun _ _ _ _ h ↦ iso.equivE.injective h) ?_
    · intro s hs
      have htgt : Y.tgt (iso.equivE s) =
          iso.equivV ((quotientGraph (⊥ : Subgroup G) Y).tgt s) := by
        rw [← Y.src_rev, ← iso.map_rev, iso.map_src, SerreGraph.src_rev]
      rw [Finset.mem_filter] at hs ⊢
      exact ⟨Finset.mem_univ _, by rw [iso.map_src, hs.2.1, iso.equivV.apply_symm_apply],
        by rw [htgt, hs.2.2, iso.equivV.apply_symm_apply]⟩
    · intro s hs; refine ⟨iso.equivE.symm s, ?_, iso.equivE.apply_symm_apply s⟩
      have htgt : Y.tgt s =
          iso.equivV ((quotientGraph (⊥ : Subgroup G) Y).tgt (iso.equivE.symm s)) := by
        conv_lhs => rw [← iso.equivE.apply_symm_apply s]
        rw [← Y.src_rev, ← iso.map_rev, iso.map_src, SerreGraph.src_rev]
      rw [Finset.mem_filter] at hs ⊢
      exact ⟨Finset.mem_univ _,
        iso.equivV.injective (by rw [← iso.map_src, iso.equivE.apply_symm_apply,
          iso.equivV.apply_symm_apply, hs.2.1]),
        iso.equivV.injective (by rw [← htgt, iso.equivV.apply_symm_apply, hs.2.2])⟩
  have hDeg : (degMatrix (quotientGraph (⊥ : Subgroup G) Y) K).submatrix
      iso.equivV.symm iso.equivV.symm = degMatrix Y K := by
    refine Matrix.ext fun v₁ v₂ ↦ ?_
    rw [Matrix.submatrix_apply]
    by_cases h : v₁ = v₂
    · subst h; simp only [degMatrix_apply_eq]; congr 1
      refine Nat.cast_inj.mpr (by
        rw [valency_def, valency_def]
        exact Nat.card_congr
          { toFun := fun s ↦ ⟨iso.equivE s.1, by rw [iso.map_src, s.2, iso.equivV.apply_symm_apply]⟩
            invFun := fun s ↦ ⟨iso.equivE.symm s.1, iso.equivV.injective (by
              rw [← iso.map_src, iso.equivE.apply_symm_apply, iso.equivV.apply_symm_apply, s.2])⟩
            left_inv := fun s ↦ Subtype.ext (iso.equivE.symm_apply_apply s.1)
            right_inv := fun s ↦ Subtype.ext (iso.equivE.apply_symm_apply s.1) })
    · rw [degMatrix_apply_ne _ _ h, degMatrix_apply_ne _ _ (iso.equivV.symm.injective.ne h)]
  refine Matrix.ext fun v₁ v₂ ↦ ?_
  rw [Matrix.submatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, iharaHMatrix_def]
  have hA := congrFun (congrFun hAdj v₁) v₂
  have hD := congrFun (congrFun hDeg v₁) v₂
  simp only [Matrix.submatrix_apply] at hA hD
  have hA_int : (adjMatrix Y ℤ v₁ v₂ : K) = adjMatrix Y K v₁ v₂ := by
    rw [adjMatrix_apply, adjMatrix_apply, Int.cast_natCast]
  have hD_int : (degMatrix Y ℤ v₁ v₂ : K) = degMatrix Y K v₁ v₂ := by
    by_cases h : v₁ = v₂
    · subst h; rw [degMatrix_apply_eq, degMatrix_apply_eq, Int.cast_natCast]
    · rw [degMatrix_apply_ne _ _ h, degMatrix_apply_ne _ _ h, Int.cast_zero]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
    Polynomial.coe_mapRingHom, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_X, Polynomial.map_pow, Int.coe_castRingHom, Int.cast_sub]
  rw [hA, hD]
  by_cases h : v₁ = v₂
  · subst h
    simp only [Matrix.one_apply_eq, Int.cast_one, Polynomial.map_one, hA_int, hD_int]
    ring
  · simp only [Matrix.one_apply_ne h, Matrix.one_apply_ne (iso.equivV.symm.injective.ne h),
      Int.cast_zero, Polynomial.map_zero, hA_int, hD_int]
    ring

/-- Corollary 5.15:
$c_Y(u) = \prod_{\psi \in \widehat{G}} c(u, \psi)$ in $K\llbracket u \rrbracket$ for any
algebraically closed field $K$ of characteristic $0$. -/
theorem product_form_for_c (K G : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    [CommGroup G] [Fintype G] [Fintype (DualChars K G)]
    (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y]
    [ActsWithoutInversion G Y] [Finite Y.V] [Finite Y.E] :
    PowerSeries.map (Rat.castHom K) (iharaCFactor Y) =
      ∏ ψ : DualChars K G, artinCChar K G Y ψ := by
  classical
  let _ := Fintype.ofFinite Y.E
  let _ := Fintype.ofFinite (⊥ : Subgroup G)
  have hbot := artinCChar_bot_eq_iharaCFactor K G Y
  have hind := (formalism_two K G (⊥ : Subgroup G) Y
    (CharRep K (1 : DualChars K (⊥ : Subgroup G)))).1
  rw [← hbot, artinCChar_def, ← hind, artinCFactor_def, useful_for_induction_charRep K G
    (⊥ : Subgroup G) 1 (equivGamma K G Y), sigma_irr_charRep,
    map_charAlgHom_relNormSeries K G (⊥ : Subgroup G) 1 (equivGamma K G Y)]
  have hfilt : Finset.univ.filter
      (fun φ : DualChars K G ↦ restrictChar (⊥ : Subgroup G) φ = 1) = Finset.univ := by
    ext φ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact MonoidHom.ext fun h ↦ by rw [Subsingleton.elim h 1]; simp
  rw [hfilt]
  exact Finset.prod_congr rfl fun ψ _ ↦ by
    rw [artinCChar_def, artinCFactor_def, sigma_irr_charRep]

/-- Orbit-stabilizer counting identity for a finite commutative group acting on a finite set:
`∑ w : T, |Stab_G(w)| = |G| * |G \ T|`. -/
private lemma sum_card_stabilizer_eq (G T : Type*) [CommGroup G] [Fintype G]
    [MulAction G T] [Fintype T] :
    (∑ w : T, Nat.card (MulAction.stabilizer G w)) =
      Fintype.card G * Nat.card (MulAction.orbitRel.Quotient G T) := by
  classical
  rw [Nat.card_eq_fintype_card, ← Finset.sum_fiberwise_of_maps_to
    (g := fun w : T ↦ Quotient.mk (MulAction.orbitRel G T) w)
    (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  have horb : ∀ v : MulAction.orbitRel.Quotient G T,
      (∑ w ∈ Finset.univ.filter
        (fun w : T ↦ Quotient.mk (MulAction.orbitRel G T) w = v),
        Nat.card (MulAction.stabilizer G w)) = Fintype.card G := fun v ↦ by
    obtain ⟨w₀, rfl⟩ := Quotient.exists_rep v
    have hstab : ∀ w ∈ Finset.univ.filter
        (fun w : T ↦ Quotient.mk (MulAction.orbitRel G T) w =
          Quotient.mk (MulAction.orbitRel G T) w₀),
        Nat.card (MulAction.stabilizer G w) = Nat.card (MulAction.stabilizer G w₀) := by
      intro w hw
      obtain ⟨g, rfl⟩ := Quotient.exact (Finset.mem_filter.mp hw).2
      have heq : MulAction.stabilizer G (g • w₀) = MulAction.stabilizer G w₀ := by
        ext x; simp only [MulAction.mem_stabilizer_iff]
        exact ⟨fun hx ↦ by
          rw [← inv_smul_smul g (x • w₀), smul_comm g x w₀, hx, inv_smul_smul],
          fun hx ↦ by rw [smul_comm, hx]⟩
      rw [heq]
    rw [Finset.sum_congr rfl fun w hw ↦ hstab w hw, Finset.sum_const, smul_eq_mul]
    have hcard_orb : (Finset.univ.filter
        (fun w : T ↦ Quotient.mk (MulAction.orbitRel G T) w =
          Quotient.mk (MulAction.orbitRel G T) w₀)).card =
        Nat.card (G ⧸ MulAction.stabilizer G w₀) := by
      have hbi := MulAction.orbitEquivQuotientStabilizer G w₀
      rw [← Nat.card_congr hbi, Nat.card_eq_fintype_card, ← Finset.card_univ]
      refine Finset.card_bij (fun w hw ↦ ⟨w, Quotient.exact (Finset.mem_filter.mp hw).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        fun ⟨w, hw⟩ _ ↦ ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Quotient.sound hw⟩, rfl⟩
    rw [hcard_orb, ← Subgroup.index_eq_card, Subgroup.index_mul_card, Nat.card_eq_fintype_card]
  rw [Finset.sum_congr rfl fun v _ ↦ horb v, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_comm]

/-- Lemma 5.17:
$\sum_{\psi \in \widehat{G}} r_0(\psi) = \sum_{w \in V_Y} (m_w - 1)$. -/
theorem sum_order (K G : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    [CommGroup G] [Finite G] [Fintype (DualChars K G)]
    (Y : SerreGraph) [MulAction G Y.V] [Fintype Y.V] :
    (∑ ψ : DualChars K G, ramifiedOrbitCount (T := Y.V) ψ) =
      ∑ w : Y.V, (Nat.card (MulAction.stabilizer G w) - 1) := by
  classical
  let _ := Fintype.ofFinite G
  let isoComp (ψ : DualChars K G) : Submodule K (PermModule K G Y.V) :=
    LinearMap.range (Algebra.lsmul K K (PermModule K G Y.V) (charIdem K ψ))
  have hiso : ∀ ψ : DualChars K G,
      Module.finrank K (isoComp ψ) + ramifiedOrbitCount (T := Y.V) ψ =
        Nat.card (MulAction.orbitRel.Quotient G Y.V) :=
    fun ψ ↦ by
      have hdim := finrank_isoComponent_eq_sub K G Y.V ψ
      have hle : ramifiedOrbitCount (T := Y.V) ψ ≤
          Nat.card (MulAction.orbitRel.Quotient G Y.V) := by
        rw [ramifiedOrbitCount_def, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Fintype.card_subtype_le _
      change Module.finrank K (isoComp ψ) = _ at hdim
      omega
  have hsum_iso : (∑ ψ : DualChars K G, Module.finrank K (isoComp ψ)) = Fintype.card Y.V := by
    let e : PermModule K G Y.V ≃ₗ[K] ((ψ : DualChars K G) → isoComp ψ) :=
      { toFun := fun x ψ ↦ ⟨charIdem K ψ • x, ⟨x, rfl⟩⟩
        invFun := fun f ↦ ∑ ψ : DualChars K G, (f ψ).1
        left_inv := fun x ↦ by
          change ∑ ψ : DualChars K G, charIdem K ψ • x = x
          rw [← Finset.sum_smul,
            show (∑ ψ : DualChars K G, charIdem K ψ) = 1 by convert sum_charIdem K G, one_smul]
        right_inv := fun f ↦ funext fun ψ ↦ Subtype.ext (by
          change charIdem K ψ • ∑ χ : DualChars K G, (f χ).1 = (f ψ).1
          rw [Finset.smul_sum, Finset.sum_eq_single ψ]
          · obtain ⟨y, hy⟩ := (f ψ).2
            rw [← hy]; change charIdem K ψ • (charIdem K ψ • y) = charIdem K ψ • y
            rw [smul_smul, (isIdempotentElem_charIdem K ψ).eq]
          · intro χ _ hne
            obtain ⟨y, hy⟩ := (f χ).2
            rw [← hy]; change charIdem K ψ • (charIdem K χ • y) = 0
            rw [smul_smul, charIdem_mul, ite_eq_right hne.symm, zero_smul]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot)
        map_add' := fun x y ↦ funext fun ψ ↦ Subtype.ext (smul_add _ _ _)
        map_smul' := fun c x ↦ funext fun ψ ↦ Subtype.ext (smul_comm _ _ _) }
    have hfr := LinearEquiv.finrank_eq e
    have hpi : Module.finrank K ((ψ : DualChars K G) → isoComp ψ) =
        ∑ ψ : DualChars K G, Module.finrank K (isoComp ψ) := by
      let _ (ψ : DualChars K G) : Module.Free K ↥(isoComp ψ) :=
        Module.Free.of_divisionRing K ↥(isoComp ψ)
      exact Module.finrank_pi_fintype (R := K)
    have hperm : Module.finrank K (PermModule K G Y.V) = Fintype.card Y.V :=
      Module.finrank_eq_card_basis (permModuleBasis K G Y.V)
    rw [hpi, hperm] at hfr
    exact hfr.symm
  have hsum_add :
      (∑ ψ : DualChars K G, Module.finrank K (isoComp ψ)) +
      (∑ ψ : DualChars K G, ramifiedOrbitCount (T := Y.V) ψ) =
      Fintype.card (DualChars K G) * Nat.card (MulAction.orbitRel.Quotient G Y.V) := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun ψ _ ↦ hiso ψ, Finset.sum_const,
      Finset.card_univ, smul_eq_mul]
  have hcard_dual : Fintype.card (DualChars K G) = Fintype.card G := by
    let _ := Fintype.ofFinite (G ⧸ (⊥ : Subgroup G))
    have h := card_restrictChar_fiber K G (⊥ : Subgroup G) 1
    have hfilt : Finset.univ.filter
        (fun φ : DualChars K G ↦ restrictChar (⊥ : Subgroup G) φ = 1) = Finset.univ := by
      ext φ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact MonoidHom.ext fun x ↦ by rw [Subsingleton.elim x 1]; simp
    have hq : Fintype.card (G ⧸ (⊥ : Subgroup G)) = Fintype.card G := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (⊥ : Subgroup G)
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_unique, mul_one] at h1
      exact h1.symm
    rw [hfilt, Finset.card_univ] at h
    exact h.trans hq
  have hsum_ram := sum_card_stabilizer_eq G Y.V
  have hsum_sub :
      (∑ w : Y.V, (Nat.card (MulAction.stabilizer G w) - 1)) + Fintype.card Y.V =
      ∑ w : Y.V, Nat.card (MulAction.stabilizer G w) := by
    rw [show Fintype.card Y.V = ∑ _w : Y.V, 1 by simp, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ ↦ Nat.sub_add_cancel
      (Nat.card_pos (α := MulAction.stabilizer G w))
  rw [hsum_iso, hcard_dual] at hsum_add
  omega

/-- Remark 5.16: when `G` acts freely on directed edges without
inversion, $\chi(Y) = |G|\chi(Y_G) - \sum_{\psi \in \widehat{G}} r_0(\psi)$, expressing
Corollary 5.15 as the Baker–Norine Riemann–Hurwitz formula. -/
theorem rh_disguised (K G : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    [CommGroup G] [Fintype G] [Fintype (DualChars K G)]
    (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y]
    [ActsWithoutInversion G Y] [ActsFreelyOnDarts G Y]
    [Finite Y.V] [Finite Y.E] :
    eulerChar Y = (Fintype.card G : ℤ) * eulerChar (quotientGraph G Y) -
      (∑ ψ : DualChars K G, (ramifiedOrbitCount (T := Y.V) ψ : ℤ)) := by
  classical
  let _ := Fintype.ofFinite Y.V
  let _ := Fintype.ofFinite Y.E
  have _ : Finite (quotientGraph G Y).V := Quotient.finite _
  have _ : Finite (quotientGraph G Y).E := Quotient.finite _
  let _ := Fintype.ofFinite (quotientGraph G Y).V
  let _ := Fintype.ofFinite (quotientGraph G Y).E
  have hE : (Nat.card Y.E : ℤ) = (Fintype.card G : ℤ) * (Nat.card (quotientGraph G Y).E : ℤ) := by
    let mkE : Y.E → (quotientGraph G Y).E := fun e ↦ Quotient.mk (MulAction.orbitRel G Y.E) e
    let repE (q : (quotientGraph G Y).E) : Y.E := Quotient.out (s := MulAction.orbitRel G Y.E) q
    have hrepE : ∀ q : (quotientGraph G Y).E, mkE (repE q) = q :=
      fun q ↦ Quotient.out_eq (s := MulAction.orbitRel G Y.E) q
    have hex (e : Y.E) : ∃ g : G, g • repE (mkE e) = e :=
      Quotient.exact (hrepE (mkE e)).symm
    let pick (e : Y.E) : G := (hex e).choose
    have hpick (e : Y.E) : pick e • repE (mkE e) = e := (hex e).choose_spec
    let eE : G × (quotientGraph G Y).E ≃ Y.E :=
      { toFun := fun p ↦ p.1 • repE p.2
        invFun := fun e ↦ (pick e, mkE e)
        left_inv := fun ⟨g, q⟩ ↦ by
          have hmk : mkE (g • repE q) = q :=
            (Quotient.sound (s := MulAction.orbitRel G Y.E) ⟨g, rfl⟩).trans (hrepE q)
          have hp0 : pick (g • repE q) • repE (mkE (g • repE q)) = g • repE q :=
            hpick (g • repE q)
          have hp : pick (g • repE q) • repE q = g • repE q := by
            rw [hmk] at hp0; exact hp0
          have hinv : ((pick (g • repE q))⁻¹ * g) • repE q = repE q := by
            rw [mul_smul]
            conv_lhs => rhs; rw [← hp]
            rw [inv_smul_smul]
          have hg : pick (g • repE q) = g :=
            inv_mul_eq_one.mp (ActsFreelyOnDarts.eq_one_of_smul_eq hinv)
          exact Prod.ext hg hmk
        right_inv := hpick }
    have hcard : Nat.card Y.E = Fintype.card G * Nat.card (quotientGraph G Y).E := by
      rw [← Nat.card_congr eE, Nat.card_prod, Nat.card_eq_fintype_card]
    exact_mod_cast hcard
  have hG_E : (Nat.card Y.GeomEdge : ℤ) =
      (Fintype.card G : ℤ) * (Nat.card (quotientGraph G Y).GeomEdge : ℤ) := by
    have h2Y := two_mul_card_geomEdge Y
    have h2X := two_mul_card_geomEdge (quotientGraph G Y)
    rw [← Nat.card_eq_fintype_card] at h2Y h2X
    have h2Y' : (2 : ℤ) * (Nat.card Y.GeomEdge : ℤ) = (Nat.card Y.E : ℤ) := by exact_mod_cast h2Y
    have h2X' : (2 : ℤ) * (Nat.card (quotientGraph G Y).GeomEdge : ℤ) =
        (Nat.card (quotientGraph G Y).E : ℤ) := by exact_mod_cast h2X
    rw [← h2Y', ← h2X'] at hE
    linarith
  have hsum := sum_order K G Y
  have hV_nat : Fintype.card Y.V + ∑ ψ : DualChars K G, ramifiedOrbitCount (T := Y.V) ψ =
      Fintype.card G * Fintype.card (quotientGraph G Y).V := by
    rw [hsum]
    have hsum_sub : (∑ w : Y.V, (Nat.card (MulAction.stabilizer G w) - 1)) + Fintype.card Y.V =
        ∑ w : Y.V, Nat.card (MulAction.stabilizer G w) := by
      rw [show Fintype.card Y.V = ∑ _w : Y.V, 1 by simp, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun w _ ↦ Nat.sub_add_cancel
        (Nat.card_pos (α := MulAction.stabilizer G w))
    have hsum_ram := sum_card_stabilizer_eq G Y.V
    change (∑ w : Y.V, Nat.card (MulAction.stabilizer G w)) =
      Fintype.card G * Nat.card (quotientGraph G Y).V at hsum_ram
    rw [Nat.card_eq_fintype_card] at hsum_ram
    omega
  rw [eul_form Y, eul_form (quotientGraph G Y), hG_E]
  have hV_int : (Fintype.card Y.V : ℤ) +
      (∑ ψ : DualChars K G, (ramifiedOrbitCount (T := Y.V) ψ : ℤ)) =
      (Fintype.card G : ℤ) * (Fintype.card (quotientGraph G Y).V : ℤ) := by
    exact_mod_cast hV_nat
  linarith

/-- Corollary 5.18:
$h_Y(u) = \prod_{\psi \in \widehat{G}} h(u, \psi)$ in $K[u]$ for any algebraically closed
field $K$ of characteristic $0$. -/
theorem prod_formula_th (K G : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    [CommGroup G] [Fintype G] [Fintype (DualChars K G)]
    (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y]
    [ActsWithoutInversion G Y] [Fintype Y.V] [Fintype Y.E] [DecidableEq Y.V] :
    (iharaHPoly Y).map (Int.castRingHom K) =
      ∏ ψ : DualChars K G, artinHChar K G Y ψ := by
  classical
  let _ := Fintype.ofFinite (⊥ : Subgroup G)
  have hbot := artinHChar_bot_eq_iharaHPoly K G Y
  have hind := (formalism_two K G (⊥ : Subgroup G) Y
    (CharRep K (1 : DualChars K (⊥ : Subgroup G)))).2.1
  apply Polynomial.coe_injective (R := K)
  rw [← hbot, artinHChar_def, ← hind, artinHPoly_def, ← sigmaMap_coe_poly,
    useful_for_induction_charRep K G (⊥ : Subgroup G) 1 (equivEta K G Y : PowerSeries _),
    sigma_irr_charRep, map_charAlgHom_relNormSeries K G (⊥ : Subgroup G) 1]
  have hfilt : Finset.univ.filter
      (fun φ : DualChars K G ↦ restrictChar (⊥ : Subgroup G) φ = 1) = Finset.univ := by
    ext φ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact MonoidHom.ext fun h ↦ by rw [Subsingleton.elim h 1]; simp
  rw [hfilt]
  change (∏ φ : DualChars K G, PowerSeries.map (charAlgHom φ).toRingHom
      ((equivEta K G Y : Polynomial (MonoidAlgebra K G)) : PowerSeries _)) =
    Polynomial.coeToPowerSeries.ringHom (∏ ψ : DualChars K G, artinHChar K G Y ψ)
  rw [map_prod]
  exact Finset.prod_congr rfl fun ψ _ ↦ by
    rw [artinHChar_def, artinHPoly_def]
    exact ((sigmaMap_coe_poly K G (CharRep K ψ) (equivEta K G Y)).symm.trans
      (sigma_irr_charRep ψ (equivEta K G Y : PowerSeries _))).symm

end ArtinFormalismCore

/-! ### §3. Example 5.12, Inflation Failure, and §5.4 Examples -/

section ArtinExamples

/-- Trivial character $\psi_0$ of $G = \mathbb{Z}/4\mathbb{Z}$ for Example 5.12. -/
def ex22Char0 : DualChars ℂ ex11Group := ex67MkChar 1 (one_pow 4)

/-- Unique order-2 character $\psi_1$ of $G = \mathbb{Z}/4\mathbb{Z}$ for Example 5.12. -/
def ex22Char1 : DualChars ℂ ex11Group := ex67MkChar (-1) (Units.ext (by norm_num))

/-- Order-4 character $\psi_2$ ($\bar{1} \mapsto i$) of $G = \mathbb{Z}/4\mathbb{Z}$. -/
noncomputable def ex22Char2 : DualChars ℂ ex11Group :=
  ex67MkChar (Units.mk0 Complex.I Complex.I_ne_zero)
    (Units.ext (by simp [Units.val_pow_eq_pow_val]))

/-- Order-4 character $\psi_3$ ($\bar{1} \mapsto -i$) of $G = \mathbb{Z}/4\mathbb{Z}$. -/
noncomputable def ex22Char3 : DualChars ℂ ex11Group :=
  ex67MkChar (-Units.mk0 Complex.I Complex.I_ne_zero)
    (Units.ext (by
      simp [Units.val_pow_eq_pow_val, (by ring : (-Complex.I) ^ 4 = (Complex.I ^ 2) ^ 2)]))

private lemma ex22_dualChars_univ :
    let _ : Fintype (DualChars ℂ ex11Group) := by classical exact inferInstance
    let _ : DecidableEq (DualChars ℂ ex11Group) := by classical exact Classical.decEq _
    (Finset.univ : Finset (DualChars ℂ ex11Group)) =
      {ex22Char0, ex22Char1, ex22Char2, ex22Char3} := by
  classical
  ext ψ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  let u : ℂ := (ψ (Multiplicative.ofAdd (1 : ZMod 4)) : ℂ)
  have hu4 : u ^ 4 = 1 := by
    have h1 := congrArg Units.val (map_pow ψ (Multiplicative.ofAdd (1 : ZMod 4)) 4)
    have hgen : (Multiplicative.ofAdd (1 : ZMod 4)) ^ 4 = 1 := by
      rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one]; rfl
    rw [hgen, map_one, Units.val_one] at h1
    simpa [u] using h1.symm
  have hfac : (u - 1) * (u + 1) * (u - Complex.I) * (u + Complex.I) = 0 := by
    have : (u - 1) * (u + 1) * (u - Complex.I) * (u + Complex.I) = u ^ 4 - 1 := by
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination -(u ^ 2 - 1) * hI
    rw [this, hu4, sub_self]
  have hchar_eq : ∀ (v : ℂˣ) (hv : v ^ 4 = 1),
      u = (v : ℂ) → ψ = ex67MkChar v hv := fun v hv huv ↦ by
    refine MonoidHom.ext fun g ↦ Units.ext ?_
    have hg : g = (Multiplicative.ofAdd (1 : ZMod 4)) ^ g.toAdd.val :=
      Multiplicative.toAdd.injective (by simp)
    conv_lhs => rw [hg, map_pow]
    have hR : ((ex67MkChar v hv g : ℂˣ) : ℂ) = (v : ℂ) ^ g.toAdd.val := by
      have h1 := ex67MkChar_apply v hv g.toAdd
      simpa using h1
    rw [hR, Units.val_pow_eq_pow_val, ← huv]
  rcases mul_eq_zero.mp hfac with h123 | h4
  · rcases mul_eq_zero.mp h123 with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact Or.inl (hchar_eq 1 (one_pow 4) (sub_eq_zero.mp h1))
      · exact Or.inr (Or.inl (hchar_eq (-1) (Units.ext (by norm_num))
          (eq_neg_of_add_eq_zero_left h2)))
    · exact Or.inr (Or.inr (Or.inl (hchar_eq (Units.mk0 Complex.I Complex.I_ne_zero)
        (Units.ext (by simp [Units.val_pow_eq_pow_val])) (sub_eq_zero.mp h3))))
  · exact Or.inr (Or.inr (Or.inr (hchar_eq (-Units.mk0 Complex.I Complex.I_ne_zero)
      (Units.ext (by
        simp [Units.val_pow_eq_pow_val, (by ring : (-Complex.I) ^ 4 = (Complex.I ^ 2) ^ 2)]))
      (eq_neg_of_add_eq_zero_left h4))))

private lemma ex22Chars_pairwise_ne :
    ex22Char0 ≠ ex22Char1 ∧ ex22Char0 ≠ ex22Char2 ∧ ex22Char0 ≠ ex22Char3 ∧
    ex22Char1 ≠ ex22Char2 ∧ ex22Char1 ≠ ex22Char3 ∧ ex22Char2 ≠ ex22Char3 := by
  have hev : ∀ (ψ₁ ψ₂ : DualChars ℂ ex11Group),
      ((ψ₁ (Multiplicative.ofAdd (1 : ZMod 4)) : ℂˣ) : ℂ) ≠
      ((ψ₂ (Multiplicative.ofAdd (1 : ZMod 4)) : ℂˣ) : ℂ) → ψ₁ ≠ ψ₂ :=
    fun _ _ hne heq ↦ hne (by rw [heq])
  have hv1 : (1 : ZMod 4).val = 1 := rfl
  have h0 : ((ex22Char0 (Multiplicative.ofAdd (1 : ZMod 4)) : ℂˣ) : ℂ) = 1 := by
    rw [ex22Char0, ex67MkChar_apply, hv1, pow_one]; simp
  have h1 : ((ex22Char1 (Multiplicative.ofAdd (1 : ZMod 4)) : ℂˣ) : ℂ) = -1 := by
    rw [ex22Char1, ex67MkChar_apply, hv1, pow_one]; simp
  have h2 : ((ex22Char2 (Multiplicative.ofAdd (1 : ZMod 4)) : ℂˣ) : ℂ) = Complex.I := by
    rw [ex22Char2, ex67MkChar_apply, hv1, pow_one]; simp
  have h3 : ((ex22Char3 (Multiplicative.ofAdd (1 : ZMod 4)) : ℂˣ) : ℂ) = -Complex.I := by
    rw [ex22Char3, ex67MkChar_apply, hv1, pow_one]; simp
  refine ⟨hev _ _ (by rw [h0, h1]; norm_num),
    hev _ _ (by rw [h0, h2]; intro h; have := congrArg Complex.im h; simp at this),
    hev _ _ (by rw [h0, h3]; intro h; have := congrArg Complex.im h; simp at this),
    hev _ _ (by rw [h1, h2]; intro h; have := congrArg Complex.im h; simp at this),
    hev _ _ (by rw [h1, h3]; intro h; have := congrArg Complex.im h; simp at this),
    hev _ _ (by rw [h2, h3]; intro h; have := congrArg Complex.im h; norm_num at this)⟩

private lemma artinHChar_ex11_mkChar (u : ℂˣ) (hu : u ^ 4 = 1) :
    artinHChar ℂ ex11Group ex11Graph (ex67MkChar u hu) =
      1 + Polynomial.C ((2 : ℂ)⁻¹ * (1 - 4 * (u : ℂ) - (u : ℂ) ^ 2 - 4 * (u : ℂ) ^ 3)) *
          Polynomial.X ^ 2 +
        Polynomial.C ((3 : ℂ) / 2 * (1 + (u : ℂ) ^ 2)) * Polynomial.X ^ 4 := by
  rw [artinHChar_eq_map, ex11_equivEta ℂ]
  simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_X, Polynomial.map_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    map_smul, map_sub, map_add, charAlgHom_single, ex67MkChar_apply, smul_eq_mul]
  rw [show (0 : ZMod 4).val = 0 from rfl, show (1 : ZMod 4).val = 1 from rfl,
    show (2 : ZMod 4).val = 2 from rfl, show (3 : ZMod 4).val = 3 from rfl, pow_zero, pow_one]
  congr 2
  · congr 2; congr 1; ring
  · congr 1; congr 1; ring

/-- Example 5.12: explicit values of $h(u, \psi_j)$ for the four characters
$\psi_0, \psi_1, \psi_2, \psi_3$ of $G = \mathbb{Z}/4\mathbb{Z}$ on `ex11Graph`. -/
theorem ex22_artinHChar :
    artinHChar ℂ ex11Group ex11Graph ex22Char0 =
      1 - 4 * Polynomial.X ^ 2 + 3 * Polynomial.X ^ 4 ∧
    artinHChar ℂ ex11Group ex11Graph ex22Char1 =
      1 + 4 * Polynomial.X ^ 2 + 3 * Polynomial.X ^ 4 ∧
    artinHChar ℂ ex11Group ex11Graph ex22Char2 = 1 + Polynomial.X ^ 2 ∧
    artinHChar ℂ ex11Group ex11Graph ex22Char3 = 1 + Polynomial.X ^ 2 := by
  have hI3 : (-Complex.I) ^ 3 = Complex.I := by rw [pow_three, neg_mul_neg, Complex.I_mul_I]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ex22Char0, artinHChar_ex11_mkChar]; simp only [Units.val_one, one_pow, mul_one]
    norm_num [map_ofNat]; ring
  · rw [ex22Char1, artinHChar_ex11_mkChar]; simp only [Units.val_neg, Units.val_one]
    norm_num [map_ofNat]
  · rw [ex22Char2, artinHChar_ex11_mkChar, Units.val_mk0, Complex.I_sq, Complex.I_pow_three]
    have h1 : (2 : ℂ)⁻¹ * (1 - 4 * Complex.I - -1 - 4 * -Complex.I) = 1 := by ring
    have h2 : (3 : ℂ) / 2 * (1 + -1) = 0 := by ring
    rw [h1, h2]; simp
  · rw [ex22Char3, artinHChar_ex11_mkChar, Units.val_neg, Units.val_mk0, neg_sq, Complex.I_sq, hI3]
    have h1 : (2 : ℂ)⁻¹ * (1 - 4 * -Complex.I - -1 - 4 * Complex.I) = 1 := by ring
    have h2 : (3 : ℂ) / 2 * (1 + -1) = 0 := by ring
    rw [h1, h2]; simp

/-- Example 5.12: explicit values of $c(u, \psi_j)$ for $\psi_0, \dots, \psi_3$:
$c(u, \psi_0) = c(u, \psi_1) = 1$ and $c(u, \psi_2) = c(u, \psi_3) = 1 - u^2$. -/
theorem ex22_artinCChar :
    artinCChar ℂ ex11Group ex11Graph ex22Char0 = 1 ∧
    artinCChar ℂ ex11Group ex11Graph ex22Char1 = 1 ∧
    artinCChar ℂ ex11Group ex11Graph ex22Char2 = 1 - (PowerSeries.X : ℂ⟦X⟧) ^ 2 ∧
    artinCChar ℂ ex11Group ex11Graph ex22Char3 = 1 - (PowerSeries.X : ℂ⟦X⟧) ^ 2 := by
  classical
  have _ : Finite (quotientGraph ex11Group ex11Graph).V := Quotient.finite _
  have _ : Finite (quotientGraph ex11Group ex11Graph).E := Quotient.finite _
  have hchiX : eulerChar (quotientGraph ex11Group ex11Graph) = 0 := by
    rw [serreGraphIso_eulerChar_eq (quotientTopVoltageGraphIso ex11BaseGraph ex11Subgroups
      ex11Voltage isVoltageAssignment_ex11Voltage), eul_form ex11BaseGraph]
    have hV : Fintype.card ex11BaseGraph.V = 2 := by decide
    have hE : Nat.card ex11BaseGraph.GeomEdge = 2 := by
      have h2 := two_mul_card_geomEdge ex11BaseGraph
      have hE4 : Fintype.card ex11BaseGraph.E = 4 := by decide
      omega
    rw [hV, hE]; norm_num
  have hsub (ψ : DualChars ℂ ex11Group) (v : Fin 2) :
      ex11Subgroups v ≤ ψ.ker ↔ v = 0 ∨ ((ψ (Multiplicative.ofAdd 2) : ℂˣ) : ℂ) = 1 := by
    fin_cases v
    · simp only [Fin.zero_eta, Fin.isValue, true_or, iff_true]; intro g hg
      rw [(mem_ex11Subgroups_iff 0 g).mp hg |>.resolve_right (by simp) |>.2]; exact ψ.ker.one_mem
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, false_or]
      refine ⟨fun h ↦ congrArg Units.val (MonoidHom.mem_ker.mp
        (h ((mem_ex11Subgroups_iff 1 _).mpr (Or.inr ⟨rfl, Or.inr rfl⟩)))), fun h g hg ↦ ?_⟩
      rcases ((mem_ex11Subgroups_iff 1 g).mp hg).resolve_left (by simp) |>.2 with rfl | rfl
      · exact ψ.ker.one_mem
      · exact MonoidHom.mem_ker.mpr (Units.ext h)
  have hcount (u : ℂˣ) (hu : u ^ 4 = 1) :
      voltageRamifiedCount (X := ex11BaseGraph) ex11Subgroups (ex67MkChar u hu) =
        if (u : ℂ) ^ 2 = 1 then 0 else 1 := by
    have hev : ((ex67MkChar u hu (Multiplicative.ofAdd 2) : ℂˣ) : ℂ) = (u : ℂ) ^ 2 := by
      rw [ex67MkChar_apply]; rfl
    split_ifs with h2
    · rw [voltageRamifiedCount_def]; simp [hsub, hev, h2]
    · rw [voltageRamifiedCount_def, show (Finset.univ.filter fun v : Fin 2 ↦
        ¬ ex11Subgroups v ≤ (ex67MkChar u hu).ker) = {1} by
        ext v; fin_cases v <;> simp [hsub, hev, h2]]; rfl
  have hrc : ∀ ψ : DualChars ℂ ex11Group,
      artinCChar ℂ ex11Group ex11Graph ψ =
        ((oneSubXSqSeriesUnit ℂ ^
          ((voltageRamifiedCount (X := ex11BaseGraph) ex11Subgroups ψ : ℤ)) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) :=
    fun ψ ↦ by
      rw [art_c_char_free, hchiX,
        ← voltageRamifiedCount_eq_ramifiedOrbitCount ℂ ex11BaseGraph ex11Subgroups
          ex11Voltage isVoltageAssignment_ex11Voltage ψ, sub_zero]
  refine ⟨by rw [hrc, ex22Char0, hcount]; norm_num,
    by rw [hrc, ex22Char1, hcount]; norm_num,
    by rw [hrc, ex22Char2, hcount]; norm_num [Complex.I_sq],
    by rw [hrc, ex22Char3, hcount]; norm_num [Complex.I_sq]⟩

/-- Example 5.12: character-idempotent expansions of $\eta_Y(u)$ and $\gamma_Y(u)$
over the four characters of $\mathbb{Z}/4\mathbb{Z}$. -/
theorem ex22_idempotent_expansions :
    equivEta ℂ ex11Group ex11Graph =
      (artinHChar ℂ ex11Group ex11Graph ex22Char0).map (Algebra.ofId ℂ _).toRingHom *
        Polynomial.C (charIdem ℂ ex22Char0) +
      (artinHChar ℂ ex11Group ex11Graph ex22Char1).map (Algebra.ofId ℂ _).toRingHom *
        Polynomial.C (charIdem ℂ ex22Char1) +
      (artinHChar ℂ ex11Group ex11Graph ex22Char2).map (Algebra.ofId ℂ _).toRingHom *
        Polynomial.C (charIdem ℂ ex22Char2) +
      (artinHChar ℂ ex11Group ex11Graph ex22Char3).map (Algebra.ofId ℂ _).toRingHom *
        Polynomial.C (charIdem ℂ ex22Char3) ∧
    equivGamma ℂ ex11Group ex11Graph =
      PowerSeries.C (charIdem ℂ ex22Char0) +
      PowerSeries.C (charIdem ℂ ex22Char1) +
      (1 - (PowerSeries.X : (MonoidAlgebra ℂ ex11Group)⟦X⟧) ^ 2) *
        PowerSeries.C (charIdem ℂ ex22Char2) +
      (1 - (PowerSeries.X : (MonoidAlgebra ℂ ex11Group)⟦X⟧) ^ 2) *
        PowerSeries.C (charIdem ℂ ex22Char3) := by
  classical
  let _ : Fintype (DualChars ℂ ex11Group) := inferInstance
  rcases ex22Chars_pairwise_ne with ⟨h01, h02, h03, h12, h13, h23⟩
  rcases ex22_artinCChar with ⟨hc0, hc1, hc2, hc3⟩
  have huniv := ex22_dualChars_univ
  have hsmulP : ∀ (p : ℂ[X]) (c : MonoidAlgebra ℂ ex11Group),
      p • Polynomial.C c =
        p.map (Algebra.ofId ℂ (MonoidAlgebra ℂ ex11Group)).toRingHom * Polynomial.C c :=
    fun p c ↦ by
      rw [Algebra.smul_def]; rfl
  have hsmulS : ∀ (f : ℂ⟦X⟧) (c : MonoidAlgebra ℂ ex11Group),
      f • PowerSeries.C c =
        PowerSeries.map (Algebra.ofId ℂ (MonoidAlgebra ℂ ex11Group)).toRingHom f *
          PowerSeries.C c :=
    fun f c ↦ by
      rw [Algebra.smul_def]; rfl
  refine ⟨?_, ?_⟩
  · rw [equivEta_eq_sum_charIdem ℂ ex11Group ex11Graph, huniv,
      Finset.sum_insert (by simp [h01, h02, h03]),
      Finset.sum_insert (by simp [h12, h13]),
      Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
    simp_rw [hsmulP]
    ring
  · rw [equivGamma_eq_sum_charIdem ℂ ex11Group ex11Graph, huniv,
      Finset.sum_insert (by simp [h01, h02, h03]),
      Finset.sum_insert (by simp [h12, h13]),
      Finset.sum_insert (by simp [h23]), Finset.sum_singleton,
      hc0, hc1, hc2, hc3]
    simp_rw [hsmulS]
    simp only [map_one, one_mul, map_sub, map_pow, PowerSeries.map_X]
    ring

/-- Failure of the inflation property in §5.4 (lines 1590–1594): for `ex11BaseGraph` ($X$) and
`ex11Graph` ($Y$), $h_X(u) = (1 - u^2)^2$ and $c_X(u) = 1$, whereas
$h(u, \psi_0) = 1 - 4u^2 + 3u^4 \ne h_X(u)$. -/
theorem inflation_failure_ex11 :
    iharaHPoly ex11BaseGraph = (1 - Polynomial.X ^ 2) ^ 2 ∧
    iharaCFactor ex11BaseGraph = 1 ∧
    artinHChar ℂ ex11Group ex11Graph ex22Char0 =
      1 - 4 * Polynomial.X ^ 2 + 3 * Polynomial.X ^ 4 ∧
    (iharaHPoly ex11BaseGraph).map (Int.castRingHom ℂ) ≠
      artinHChar ℂ ex11Group ex11Graph ex22Char0 := by
  have hhX : iharaHPoly ex11BaseGraph = (1 - Polynomial.X ^ 2) ^ 2 := by
    rw [iharaHPoly_def, iharaHMatrix_def, Matrix.det_fin_two]
    have hA00 : adjMatrix ex11BaseGraph ℤ 0 0 = 0 := by rw [adjMatrix_apply]; decide
    have hA01 : adjMatrix ex11BaseGraph ℤ 0 1 = 2 := by rw [adjMatrix_apply]; decide
    have hA10 : adjMatrix ex11BaseGraph ℤ 1 0 = 2 := by rw [adjMatrix_apply]; decide
    have hA11 : adjMatrix ex11BaseGraph ℤ 1 1 = 0 := by rw [adjMatrix_apply]; decide
    have hD0 : degMatrix ex11BaseGraph ℤ 0 0 = 2 := by
      rw [degMatrix_apply_eq, valency_def, Nat.card_eq_fintype_card]; decide
    have hD1 : degMatrix ex11BaseGraph ℤ 1 1 = 2 := by
      rw [degMatrix_apply_eq, valency_def, Nat.card_eq_fintype_card]; decide
    have hD01 : degMatrix ex11BaseGraph ℤ 0 1 = 0 := degMatrix_apply_ne _ _ (by decide)
    have hD10 : degMatrix ex11BaseGraph ℤ 1 0 = 0 := degMatrix_apply_ne _ _ (by decide)
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
      Matrix.one_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, hA00, hA01, hA10, hA11,
      hD0, hD1, hD01, hD10]
    simp only [map_zero, map_ofNat, smul_eq_mul, mul_zero, sub_zero, zero_sub,
      show (2 : ℤ) - 1 = 1 by decide, map_one]
    ring
  have hcX : iharaCFactor ex11BaseGraph = 1 := by
    have hchiX : eulerChar ex11BaseGraph = 0 := by
      rw [eul_form ex11BaseGraph]
      have hV : Fintype.card ex11BaseGraph.V = 2 := by decide
      have hE : Nat.card ex11BaseGraph.GeomEdge = 2 := by
        have h2 := two_mul_card_geomEdge ex11BaseGraph
        have hE4 : Fintype.card ex11BaseGraph.E = 4 := by decide
        omega
      rw [hV, hE]; norm_num
    rw [iharaCFactor_def, hchiX]; simp
  have hh0 := ex22_artinHChar.1
  refine ⟨hhX, hcX, hh0, fun heq ↦ ?_⟩
  rw [hhX, hh0] at heq
  have hc2 := congrArg (fun p : ℂ[X] ↦ p.coeff 2) heq
  simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X] at hc2
  have hL : ((1 - (Polynomial.X : ℂ[X]) ^ 2) ^ 2).coeff 2 = -2 := by
    rw [show (1 - (Polynomial.X : ℂ[X]) ^ 2) ^ 2 =
      1 - 2 * Polynomial.X ^ 2 + Polynomial.X ^ 4 by ring]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
  have hR : (1 - 4 * (Polynomial.X : ℂ[X]) ^ 2 + 3 * Polynomial.X ^ 4).coeff 2 = -4 := by
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
  rw [hL, hR] at hc2
  norm_num at hc2

/-- §5.4 Example 1 (lines 1666–1680): for `ex11Graph`, $\chi(Y) = -2$,
$c_Y(u) = (1 - u^2)^2 = \prod_{j=0}^3 c(u, \psi_j)$. -/
theorem ex54_c_product_and_rh :
    eulerChar ex11Graph = -2 ∧
    PowerSeries.map (Rat.castHom ℂ) (iharaCFactor ex11Graph) =
      (1 - (PowerSeries.X : ℂ⟦X⟧) ^ 2) ^ 2 ∧
    PowerSeries.map (Rat.castHom ℂ) (iharaCFactor ex11Graph) =
      artinCChar ℂ ex11Group ex11Graph ex22Char0 *
      artinCChar ℂ ex11Group ex11Graph ex22Char1 *
      artinCChar ℂ ex11Group ex11Graph ex22Char2 *
      artinCChar ℂ ex11Group ex11Graph ex22Char3 := by
  have hchiY : eulerChar ex11Graph = -2 := by
    rw [eul_form ex11Graph, ← Nat.card_eq_fintype_card, ex11_card_vertices, ex11_card_geomEdges]
    norm_num
  have hcY : PowerSeries.map (Rat.castHom ℂ) (iharaCFactor ex11Graph) =
      (1 - (PowerSeries.X : ℂ⟦X⟧) ^ 2) ^ 2 := by
    rw [iharaCFactor_def, hchiY]
    have hpow : (oneSubXSqUnit ^ (-(-2 : ℤ)) : (PowerSeries ℚ)ˣ) = oneSubXSqUnit ^ (2 : ℕ) := by
      norm_num
    rw [hpow, Units.val_pow_eq_pow_val, coe_oneSubXSqUnit, map_pow, map_sub, map_one, map_pow,
      PowerSeries.map_X]
  rcases ex22_artinCChar with ⟨hc0, hc1, hc2, hc3⟩
  refine ⟨hchiY, hcY, ?_⟩
  rw [hcY, hc0, hc1, hc2, hc3]; ring

/-- §5.4 Example 2 (lines 1708–1720): for `ex11Graph`,
$h_Y(u) = 1 + 2u^2 - 9u^4 - 20u^6 - u^8 + 18u^{10} + 9u^{12} = \prod_{j=0}^3 h(u, \psi_j)$. -/
theorem ex54_h_product :
    let _ : Fintype ex11Graph.V := by classical exact Fintype.ofFinite _
    let _ : DecidableEq ex11Graph.V := by classical exact Classical.decEq _
    (iharaHPoly ex11Graph).map (Int.castRingHom ℂ) =
      1 + 2 * Polynomial.X ^ 2 - 9 * Polynomial.X ^ 4 - 20 * Polynomial.X ^ 6 -
        Polynomial.X ^ 8 + 18 * Polynomial.X ^ 10 + 9 * Polynomial.X ^ 12 ∧
    (iharaHPoly ex11Graph).map (Int.castRingHom ℂ) =
      artinHChar ℂ ex11Group ex11Graph ex22Char0 *
      artinHChar ℂ ex11Group ex11Graph ex22Char1 *
      artinHChar ℂ ex11Group ex11Graph ex22Char2 *
      artinHChar ℂ ex11Group ex11Graph ex22Char3 := by
  classical
  let _ : Fintype ex11Graph.V := Fintype.ofFinite _
  let _ : DecidableEq ex11Graph.V := Classical.decEq _
  let _ : Fintype (DualChars ℂ ex11Group) := inferInstance
  rcases ex22Chars_pairwise_ne with ⟨h01, h02, h03, h12, h13, h23⟩
  rcases ex22_artinHChar with ⟨hh0, hh1, hh2, hh3⟩
  have hprod : (iharaHPoly ex11Graph).map (Int.castRingHom ℂ) =
      artinHChar ℂ ex11Group ex11Graph ex22Char0 *
      artinHChar ℂ ex11Group ex11Graph ex22Char1 *
      artinHChar ℂ ex11Group ex11Graph ex22Char2 *
      artinHChar ℂ ex11Group ex11Graph ex22Char3 := by
    rw [prod_formula_th ℂ ex11Group ex11Graph, ex22_dualChars_univ,
      Finset.prod_insert (by simp [h01, h02, h03]),
      Finset.prod_insert (by simp [h12, h13]),
      Finset.prod_insert (by simp [h23]), Finset.prod_singleton]
    ring
  refine ⟨?_, hprod⟩
  rw [hprod, hh0, hh1, hh2, hh3]; ring

end ArtinExamples

end Papers.arxiv_2508_07373
end
