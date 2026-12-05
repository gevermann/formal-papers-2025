module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqiang Li, Shaobin Tan, Qing Wang,
   "Whittaker modules over the loop Virasoro algebra", arXiv:2509.24574,
   https://arxiv.org/abs/2509.24574. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24574.AffineSl2PBW

/-!
# Whittaker Modules over $\widehat{\mathfrak{sl}_2}$ (Section 5)

Formalization of the main theorems of Section 5 (lines 1225–1266) of:

* Zhiqiang Li, Shaobin Tan, Qing Wang, *Whittaker modules over the loop Virasoro algebra*,
  `arXiv:2509.24574v1`,

for the affine Lie algebra $\widehat{\mathfrak{sl}_2} = \mathfrak{sl}_2 \otimes \mathbb{C}[t,
t^{-1}] \oplus \mathbb{C}\mathbf{k}$ and its universal Whittaker modules
$W(\widehat{\mathfrak{sl}_2}, \phi, \dot{k})$ under standard Lean axioms:

1. `whittakerSpace_affineSl2_subset_hSpan`: **Proposition 5.8** (lines 1244–1247),
   $W(\widehat{\mathfrak{sl}_2}, \phi, \dot{k})_\phi \subseteq \mathrm{U}(\mathrm{h} \otimes
   \mathbb{C}[t, t^{-1}]) w_\phi$ for all $\phi \in \mathcal{A}^*$ and $\dot{k} \in \mathbb{C}$.
2. `not_isIrreducible_affineSl2_of_mem_expPolySubmodule`, `not_isIrreducible_affineSl2_at_zero`,
   `not_prop_sl2_literal`, and `not_prop_sl2_literal_isSimpleModule`: reducible direction and
   explicit counterexamples ($\phi = 0 \in \mathcal{E}$) refuting the literal statement of
   **Proposition 5.9** (`\label{sl-2}`, lines 1251–1253).
3. `whittakerSpace_affineSl2_le_span_of_notMem_expPolySubmodule`,
   `isIrreducible_universalWhittakerModule_affineSl2_iff`, and
   `isSimpleModule_universalWhittakerModule_affineSl2_iff`: **Proposition 5.9** (sharp repaired
   statement), $W(\widehat{\mathfrak{sl}_2}, \phi, \dot{k})$ is irreducible (simple) if and only
   if $\phi \notin \mathcal{E}$.
-/

public section

namespace Papers.arxiv_2509_24574

open TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct LaurentPolynomial

attribute [local instance 100] LieRing.ofAssociativeRing

section AffineSl2Setup

variable (Φ : LinearMap.BilinForm ℂ Sl2) (hΦ : Φ.lieInvariant Sl2) (hΦs : Φ.IsSymm)

private lemma affineSl2Subalg_induction (P : affineSl2Subalg Φ hΦ hΦs → Prop)
    (h0 : P 0)
    (hk : P ⟨kCenter Φ hΦ hΦs, kCenter_mem_affineSl2Subalg Φ hΦ hΦs⟩)
    (he : ∀ k : ℤ, P ⟨eLoop Φ hΦ hΦs k, eLoop_mem_affineSl2Subalg Φ hΦ hΦs k⟩)
    (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (c : ℂ) x, P x → P (c • x))
    (y : affineSl2Subalg Φ hΦ hΦs) : P y := by
  rw [← (affineSl2SubalgBasis Φ hΦ hΦs).linearCombination_repr y,
    Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_induction _ P hadd h0 fun i _ ↦ hsmul _ _ ?_
  cases i with
  | bot =>
    have hbot : affineSl2SubalgBasis Φ hΦ hΦs ⊥ =
        ⟨kCenter Φ hΦ hΦs, kCenter_mem_affineSl2Subalg Φ hΦ hΦs⟩ :=
      Subtype.ext (coe_affineSl2SubalgBasis_bot Φ hΦ hΦs)
    rwa [hbot]
  | coe k =>
    have hcoe : affineSl2SubalgBasis Φ hΦ hΦs (k : WithBot ℤ) =
        ⟨eLoop Φ hΦ hΦs k, eLoop_mem_affineSl2Subalg Φ hΦ hΦs k⟩ :=
      Subtype.ext (coe_affineSl2SubalgBasis_coe Φ hΦ hΦs k)
    rw [hcoe]
    exact he k

private lemma generic_basis_repr_add {ι V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis ι ℂ V) (v₁ v₂ : V) :
    b.repr (v₁ + v₂) = b.repr v₁ + b.repr v₂ :=
  map_add b.repr v₁ v₂

private lemma generic_basis_repr_add_apply {ι V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis ι ℂ V) (v₁ v₂ : V) (β : ι) :
    b.repr (v₁ + v₂) β = b.repr v₁ β + b.repr v₂ β := by
  rw [map_add, Finsupp.add_apply]

private lemma generic_basis_repr_sum_apply {ι κ V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis ι ℂ V) (s : Finset κ) (f : κ → V) (β : ι) :
    b.repr (∑ p ∈ s, f p) β = ∑ p ∈ s, b.repr (f p) β := by
  rw [map_sum, finsupp_finset_sum_apply]

private lemma generic_basis_repr_smul {ι V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis ι ℂ V) (c : ℂ) (v : V) (β : ι) :
    b.repr (c • v) β = c * b.repr v β := by
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul]

private lemma generic_basis_repr_self_eq_one {ι V : Type*}
    [AddCommGroup V] [Module ℂ V] (b : Module.Basis ι ℂ V) (α : ι) :
    b.repr (b α) α = 1 := by
  rw [b.repr_self, Finsupp.single_eq_same]

private lemma generic_basis_repr_self_eq_zero {ι V : Type*}
    [AddCommGroup V] [Module ℂ V] (b : Module.Basis ι ℂ V) {α β : ι} (h : α ≠ β) :
    b.repr (b α) β = 0 := by
  classical
  rw [b.repr_self, Finsupp.single_apply, ite_eq_right_iff.mpr fun hab ↦ absurd hab h]

private lemma hsum_basis_single_hDeg {V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis (PBWMode Sl2ComplDeg →₀ ℕ) ℂ V)
    (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (k : ℤ) (α β₀ : PBWMode Sl2ComplDeg →₀ ℕ)
    (m : ℤ) (hform : α = β₀ + Finsupp.single ⟨.hDeg, m⟩ 1) :
    (∑ p ∈ α.support, (b.repr (((α p : ℂ) * φ (LaurentPolynomial.T (k + p.mode))) •
        b (α - Finsupp.single p 1))) β₀) =
      (α ⟨.hDeg, m⟩ : ℂ) * φ (LaurentPolynomial.T (k + m)) := by
  classical
  have hp_mem : ⟨.hDeg, m⟩ ∈ α.support := by
    rw [Finsupp.mem_support_iff, hform, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]
    omega
  rw [Finset.sum_eq_single ⟨.hDeg, m⟩]
  · have hsub_eq : α - Finsupp.single ⟨.hDeg, m⟩ 1 = β₀ := by
      rw [hform, add_tsub_cancel_right]
    rw [hsub_eq, generic_basis_repr_smul, generic_basis_repr_self_eq_one, mul_one]
  · intro p hp hpne
    rw [generic_basis_repr_smul]
    have hsub_ne : α - Finsupp.single p 1 ≠ β₀ := by
      intro hsub
      apply hpne
      have h1 : α = β₀ + Finsupp.single p 1 := by
        rw [finsupp_eq_sub_add_single α p hp, hsub]
      have hsingle : Finsupp.single p 1 = Finsupp.single ⟨.hDeg, m⟩ 1 :=
        add_left_cancel (h1.symm.trans hform)
      exact (Finsupp.single_left_inj (by norm_num : (1 : ℕ) ≠ 0)).mp hsingle
    rw [generic_basis_repr_self_eq_zero _ hsub_ne, mul_zero]
  · intro hnot; exact absurd hp_mem hnot

private lemma hsum_basis_ne_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis (PBWMode Sl2ComplDeg →₀ ℕ) ℂ V)
    (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (k : ℤ) (α β₀ : PBWMode Sl2ComplDeg →₀ ℕ)
    (h : ∀ p ∈ α.support, α - Finsupp.single p 1 ≠ β₀) :
    (∑ p ∈ α.support, (b.repr (((α p : ℂ) * φ (LaurentPolynomial.T (k + p.mode))) •
        b (α - Finsupp.single p 1))) β₀) = 0 := by
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [generic_basis_repr_smul, generic_basis_repr_self_eq_zero _ (h p hp), mul_zero]

private lemma generic_whittaker_hadd {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    {a : LieSubalgebra ℂ L} {ψ : WhittakerFunction a} {w : UniversalWhittakerModule a ψ}
    {y₁ y₂ : a} (h₁ : ⁅(y₁ : L), w⁆ = ψ.apply y₁ • w) (h₂ : ⁅(y₂ : L), w⁆ = ψ.apply y₂ • w) :
    ⁅((y₁ + y₂ : a) : L), w⁆ = ψ.apply (y₁ + y₂) • w := by
  rw [AddMemClass.coe_add, add_lie, h₁, h₂, ψ.apply_add, add_smul]

private lemma generic_whittaker_hsmul {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    {a : LieSubalgebra ℂ L} {ψ : WhittakerFunction a} {w : UniversalWhittakerModule a ψ}
    (c : ℂ) {y₁ : a} (h₁ : ⁅(y₁ : L), w⁆ = ψ.apply y₁ • w) :
    ⁅((c • y₁ : a) : L), w⁆ = ψ.apply (c • y₁) • w := by
  rw [SetLike.val_smul, smul_lie, h₁, ψ.apply_smul, smul_smul]

private lemma generic_shifted_add {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    {a : LieSubalgebra ℂ L} (ψ : WhittakerFunction a) (w : UniversalWhittakerModule a ψ)
    (y₁ y₂ : a) :
    ⁅((y₁ + y₂ : a) : L), w⁆ - ψ.apply (y₁ + y₂) • w =
      (⁅(y₁ : L), w⁆ - ψ.apply y₁ • w) + (⁅(y₂ : L), w⁆ - ψ.apply y₂ • w) := by
  rw [AddMemClass.coe_add, ψ.apply_add, add_lie, add_smul]; abel

private lemma generic_shifted_smul {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    {a : LieSubalgebra ℂ L} (ψ : WhittakerFunction a) (w : UniversalWhittakerModule a ψ)
    (c : ℂ) (y₁ : a) :
    ⁅((c • y₁ : a) : L), w⁆ - ψ.apply (c • y₁) • w =
      c • (⁅(y₁ : L), w⁆ - ψ.apply y₁ • w) := by
  rw [SetLike.val_smul, ψ.apply_smul, smul_lie, ← smul_smul, smul_sub]

private lemma generic_shifted_sub_eq_sum_basis {L ι : Type*} [LieRing L] [LieAlgebra ℂ L]
    (a : LieSubalgebra ℂ L) (ψ : WhittakerFunction a)
    (b : Module.Basis ι ℂ (UniversalWhittakerModule a ψ))
    (x : a) (v : UniversalWhittakerModule a ψ) :
    ⁅(x : L), v⁆ - ψ.apply x • v =
      ∑ α ∈ (b.repr v).support, (b.repr v α) • (⁅(x : L), b α⁆ - ψ.apply x • b α) := by
  conv_lhs => rw [← b.linearCombination_repr v, Finsupp.linearCombination_apply]
  change ⁅(x : L), ∑ α ∈ (b.repr v).support, (b.repr v α) • b α⁆ -
      ψ.apply x • ∑ α ∈ (b.repr v).support, (b.repr v α) • b α = _
  rw [lie_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [lie_smul, smul_comm, smul_sub]

private lemma span_whittakerGen_of_support_subset {L κ : Type*} [LieRing L] [LieAlgebra ℂ L]
    (a : LieSubalgebra ℂ L) (ψ : WhittakerFunction a)
    (b : Module.Basis κ ℂ (UniversalWhittakerModule a ψ)) (z₀ : κ)
    (hb0 : b z₀ = whittakerGen a ψ)
    {v : UniversalWhittakerModule a ψ} (hsupp : ∀ α ∈ (b.repr v).support, α = z₀) :
    v ∈ Submodule.span ℂ {whittakerGen a ψ} := by
  have hv_eq : v = ∑ α ∈ (b.repr v).support, (b.repr v α) • b α := by
    conv_lhs => rw [← b.linearCombination_repr v, Finsupp.linearCombination_apply]
    rfl
  rw [hv_eq]
  refine Submodule.sum_mem _ fun α hα ↦ ?_
  rw [hsupp α hα, hb0]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

private lemma laurent_smul_T_coeff (c : ℂ) (n m : ℤ) :
    (c • LaurentPolynomial.T n).coeff m = if n = m then c else 0 := by
  change c * (LaurentPolynomial.T n).coeff m = _
  rw [LaurentPolynomial.T_apply]
  split_ifs <;> ring

private lemma repr_add (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ)
    (v₁ v₂ : UniversalWhittakerModule (affineSl2Subalg Φ hΦ hΦs)
      (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)) :
    (affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr (v₁ + v₂) =
      (affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr v₁ +
        (affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr v₂ :=
  map_add (affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr v₁ v₂

private lemma repr_sum {ι : Type*} (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ)
    (s : Finset ι)
    (f : ι → UniversalWhittakerModule (affineSl2Subalg Φ hΦ hΦs)
      (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)) :
    (affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr (∑ i ∈ s, f i) =
      ∑ i ∈ s, (affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr (f i) :=
  map_sum (affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr f s

private lemma repr_smul_complex (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ) (c : ℂ)
    (v : UniversalWhittakerModule (affineSl2Subalg Φ hΦ hΦs)
      (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)) :
    (affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr (c • v) =
      c • (affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr v :=
  map_smul (affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr c v

private lemma uea_finset_smul_sum {ι : Type*} (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ)
    (u : UniversalEnvelopingAlgebra ℂ (AffineSl2 Φ hΦ hΦs)) (s : Finset ι)
    (f : ι → UniversalWhittakerModule (affineSl2Subalg Φ hΦ hΦs)
      (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)) :
    u • (∑ i ∈ s, f i) = ∑ i ∈ s, u • f i :=
  Finset.smul_sum

private lemma complex_smul_uea_comm (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ) (c : ℂ)
    (u : UniversalEnvelopingAlgebra ℂ (AffineSl2 Φ hΦ hΦs))
    (v : UniversalWhittakerModule (affineSl2Subalg Φ hΦ hΦs)
      (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)) :
    c • (u • v) = u • (c • v) :=
  smul_comm c u v

private lemma sum_ite_laurentAct {α : Type*} (s : Finset α)
    (p : α → Prop) [DecidablePred p] (c : α → ℂ) (m : α → ℤ)
    (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (k : ℤ) :
    (∑ a ∈ s, if p a then c a * φ (LaurentPolynomial.T (k + m a)) else 0) =
      (laurentAct (∑ a ∈ s, if p a then c a • LaurentPolynomial.T (m a) else 0) φ)
        (LaurentPolynomial.T k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ihs =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, laurentAct_add, LinearMap.add_apply, ihs]
    congr 1
    split_ifs
    · rw [laurentAct_smul, LinearMap.smul_apply, laurentAct_T_apply_T, smul_eq_mul]
    · simp

private lemma shifted_sub_eq_sum_basis (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ)
    (x : affineSl2Subalg Φ hΦ hΦs)
    (v : UniversalWhittakerModule (affineSl2Subalg Φ hΦ hΦs)
      (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)) :
    ⁅(x : AffineSl2 Φ hΦ hΦs), v⁆ - (affineSl2WhittakerFun Φ hΦ hΦs φ kDot).apply x • v =
      ∑ α ∈ ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr v).support,
        ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr v α) •
          (⁅(x : AffineSl2 Φ hΦ hΦs), affineSl2PBWBasis Φ hΦ hΦs φ kDot α⁆ -
            (affineSl2WhittakerFun Φ hΦ hΦs φ kDot).apply x •
              affineSl2PBWBasis Φ hΦ hΦs φ kDot α) :=
  generic_shifted_sub_eq_sum_basis (affineSl2Subalg Φ hΦ hΦs)
    (affineSl2WhittakerFun Φ hΦ hΦs φ kDot) (affineSl2PBWBasis Φ hΦ hΦs φ kDot) x v

private lemma shifted_eLoop_bracket_sub (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ) (k : ℤ)
    (v : UniversalWhittakerModule (affineSl2Subalg Φ hΦ hΦs)
      (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)) :
    ⁅eLoop Φ hΦ hΦs k, v⁆ -
        (affineSl2WhittakerFun Φ hΦ hΦs φ kDot).apply
          ⟨eLoop Φ hΦ hΦs k, eLoop_mem_affineSl2Subalg Φ hΦ hΦs k⟩ • v =
      (UniversalEnvelopingAlgebra.ι ℂ (eLoop Φ hΦ hΦs k) -
        algebraMap ℂ (UniversalEnvelopingAlgebra ℂ (AffineSl2 Φ hΦ hΦs))
          (φ (LaurentPolynomial.T k))) • v := by
  rw [sub_smul, algebraMap_smul, TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket,
    affineSl2WhittakerFun_apply_eLoop]

private lemma shifted_kCenter_bracket_sub (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ)
    (v : UniversalWhittakerModule (affineSl2Subalg Φ hΦ hΦs)
      (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)) :
    ⁅kCenter Φ hΦ hΦs, v⁆ -
        (affineSl2WhittakerFun Φ hΦ hΦs φ kDot).apply
          ⟨kCenter Φ hΦ hΦs, kCenter_mem_affineSl2Subalg Φ hΦ hΦs⟩ • v =
      (UniversalEnvelopingAlgebra.ι ℂ (kCenter Φ hΦ hΦs) -
        algebraMap ℂ (UniversalEnvelopingAlgebra ℂ (AffineSl2 Φ hΦ hΦs)) kDot) • v := by
  rw [sub_smul, algebraMap_smul, TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket,
    affineSl2WhittakerFun_apply_kCenter]

private lemma shifted_kCenter_smul_iota_hLoop_whittakerGen
    (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ) (j : ℤ) :
    (UniversalEnvelopingAlgebra.ι ℂ (kCenter Φ hΦ hΦs) -
        algebraMap ℂ (UniversalEnvelopingAlgebra ℂ (AffineSl2 Φ hΦ hΦs)) kDot) •
      (UniversalEnvelopingAlgebra.ι ℂ (hLoop Φ hΦ hΦs j) •
        whittakerGen (affineSl2Subalg Φ hΦ hΦs) (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)) = 0 := by
  rw [← mul_smul, sub_algebraMap_mul_ι, lie_kCenter_left, map_zero, add_zero, mul_smul]
  have hk0 :
      (UniversalEnvelopingAlgebra.ι ℂ (kCenter Φ hΦ hΦs) -
          algebraMap ℂ (UniversalEnvelopingAlgebra ℂ (AffineSl2 Φ hΦ hΦs)) kDot) •
        whittakerGen (affineSl2Subalg Φ hΦ hΦs)
          (affineSl2WhittakerFun Φ hΦ hΦs φ kDot) = 0 := by
    rw [sub_smul, algebraMap_smul, iota_kCenter_smul_whittakerGen, sub_self]
  rw [hk0, smul_zero]

private lemma shifted_eLoop_smul_iota_hLoop_whittakerGen
    (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ) (k j : ℤ) :
    (UniversalEnvelopingAlgebra.ι ℂ (eLoop Φ hΦ hΦs k) -
        algebraMap ℂ (UniversalEnvelopingAlgebra ℂ (AffineSl2 Φ hΦ hΦs))
          (φ (LaurentPolynomial.T k))) •
      (UniversalEnvelopingAlgebra.ι ℂ (hLoop Φ hΦ hΦs j) •
        whittakerGen (affineSl2Subalg Φ hΦ hΦs) (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)) =
      ((-2 : ℂ) * φ (LaurentPolynomial.T (k + j))) •
        whittakerGen (affineSl2Subalg Φ hΦ hΦs) (affineSl2WhittakerFun Φ hΦ hΦs φ kDot) := by
  have hact := whittakerGen_mem_whittakerSpace (affineSl2Subalg Φ hΦ hΦs)
    (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)
    ⟨eLoop Φ hΦ hΦs (k + j), eLoop_mem_affineSl2Subalg Φ hΦ hΦs (k + j)⟩
  rw [TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket,
    affineSl2WhittakerFun_apply_eLoop] at hact
  rw [← mul_smul, sub_algebraMap_mul_ι, add_smul, mul_smul, shifted_eLoop_smul_whittakerGen,
    smul_zero, zero_add, lie_eLoop_hLoop, map_smul, smul_assoc, hact, smul_smul]

private lemma shifted_eLoop_smul_eq_zero_of_mem_whittakerSpace
    (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ) (k : ℤ)
    {v : UniversalWhittakerModule (affineSl2Subalg Φ hΦ hΦs)
      (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)}
    (hv : v ∈ whittakerSpace (affineSl2Subalg Φ hΦ hΦs)
      (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)
      (UniversalWhittakerModule (affineSl2Subalg Φ hΦ hΦs)
        (affineSl2WhittakerFun Φ hΦ hΦs φ kDot))) :
    (UniversalEnvelopingAlgebra.ι ℂ (eLoop Φ hΦ hΦs k) -
        algebraMap ℂ (UniversalEnvelopingAlgebra ℂ (AffineSl2 Φ hΦ hΦs))
          (φ (LaurentPolynomial.T k))) • v = 0 := by
  rw [← shifted_eLoop_bracket_sub Φ hΦ hΦs φ kDot k v,
    hv ⟨eLoop Φ hΦ hΦs k, eLoop_mem_affineSl2Subalg Φ hΦ hΦs k⟩, sub_self]

/-! ### 1. Proposition 5.7: Whittaker Vectors Lie in
$\mathrm{U}(\mathrm{h}\otimes\mathcal{A})w_\phi$ -/

/-- Submodule of $W(\widehat{\mathfrak{sl}_2}, \phi, \dot{k})$ spanned by PBW basis elements
supported exclusively on $\mathrm{h}$-generators ($\mathrm{lth}_{\mathrm{f}}(\alpha) = 0$),
corresponding to $\mathrm{U}(\mathrm{h} \otimes \mathbb{C}[t, t^{-1}]) w_\phi$. -/
@[expose] noncomputable def affineSl2HSpan (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ) :
    Submodule ℂ
      (UniversalWhittakerModule (affineSl2Subalg Φ hΦ hΦs)
        (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)) :=
  Submodule.span ℂ
    {v | ∃ α : PBWMode Sl2ComplDeg →₀ ℕ,
      fLen α = 0 ∧ v = affineSl2PBWBasis Φ hΦ hΦs φ kDot α}

theorem affineSl2HSpan_def (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ) :
    affineSl2HSpan Φ hΦ hΦs φ kDot =
      Submodule.span ℂ
        {v | ∃ α : PBWMode Sl2ComplDeg →₀ ℕ,
          fLen α = 0 ∧ v = affineSl2PBWBasis Φ hΦ hΦs φ kDot α} := rfl

/-- **Proposition 5.8** (`.tex:1244–1247`): for any $\phi \in \mathcal{A}^*$ and $\dot{k} \in
\mathbb{C}$, $W(\widehat{\mathfrak{sl}_2}, \phi, \dot{k})_\phi \subseteq
\mathrm{U}(\mathrm{h} \otimes \mathbb{C}[t, t^{-1}]) w_\phi$. -/
theorem whittakerSpace_affineSl2_subset_hSpan (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ) :
    whittakerSpace (affineSl2Subalg Φ hΦ hΦs) (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)
        (UniversalWhittakerModule (affineSl2Subalg Φ hΦ hΦs)
          (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)) ≤
      affineSl2HSpan Φ hΦ hΦs φ kDot := by
  classical
  intro v hv
  let S_pos := ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr v).support.filter (fun α ↦ 0 < fLen α)
  by_cases hS : S_pos.Nonempty
  · exfalso
    let R_max : ℕ := S_pos.sup fLen
    let S_R := S_pos.filter (fun α ↦ fLen α = R_max)
    have hSR : S_R.Nonempty := by
      obtain ⟨α, hα, hαeq⟩ := Finset.exists_mem_eq_sup S_pos hS fLen
      exact ⟨α, Finset.mem_filter.mpr ⟨hα, hαeq.symm⟩⟩
    let H_max : ℕ := S_R.sup hLen
    let S_RH := S_R.filter (fun α ↦ hLen α = H_max)
    have hSRH : S_RH.Nonempty := by
      obtain ⟨α, hα, hαeq⟩ := Finset.exists_mem_eq_sup S_R hSR hLen
      exact ⟨α, Finset.mem_filter.mpr ⟨hα, hαeq.symm⟩⟩
    let fModesOf (α : PBWMode Sl2ComplDeg →₀ ℕ) : Finset ℤ :=
      (α.support.filter (fun p ↦ p.deg = .fDeg)).image PBWMode.mode
    let allFModes : Finset ℤ := S_RH.biUnion fModesOf
    have hallF : allFModes.Nonempty := by
      obtain ⟨α, hα⟩ := hSRH
      have hα_pos : 0 < fLen α :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hα).1).1).2
      have hex : ∃ p ∈ α.support, p.deg = .fDeg := by
        by_contra hno
        push Not at hno
        have hf0 : fLen α = 0 := by
          simp only [fLen_def, lthAt_def, Finsupp.sum]
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          split_ifs with h
          · exact absurd h (hno p hp)
          · rfl
        omega
      obtain ⟨p, hp, hpdeg⟩ := hex
      exact ⟨p.mode, Finset.mem_biUnion.mpr ⟨α, hα, Finset.mem_image.mpr
        ⟨p, Finset.mem_filter.mpr ⟨hp, hpdeg⟩, rfl⟩⟩⟩
    let n₀ : ℤ := allFModes.max' hallF
    obtain ⟨α₀, hα₀_SRH, hn₀_in⟩ := Finset.mem_biUnion.mp (Finset.max'_mem allFModes hallF)
    obtain ⟨p₀, hp₀_filt, hp₀_mode⟩ := Finset.mem_image.mp hn₀_in
    obtain ⟨hp₀_supp, hp₀_deg⟩ := Finset.mem_filter.mp hp₀_filt
    have hp₀_eq : p₀ = ⟨.fDeg, n₀⟩ := PBWMode.ext hp₀_deg hp₀_mode
    rw [hp₀_eq] at hp₀_supp
    let allModes : Finset ℤ :=
      ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr v).support.biUnion fun α ↦
        α.support.image PBWMode.mode
    let maxM : ℤ :=
      (insert (0 : ℤ) allModes).max' (Finset.insert_nonempty 0 allModes)
    let minM : ℤ :=
      (insert (0 : ℤ) allModes).min' (Finset.insert_nonempty 0 allModes)
    let k : ℤ := maxM - minM + 1
    have hk_gt : ∀ (α : PBWMode Sl2ComplDeg →₀ ℕ) (p : PBWMode Sl2ComplDeg)
        (β : PBWMode Sl2ComplDeg →₀ ℕ) (q : PBWMode Sl2ComplDeg),
        α ∈ ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr v).support → p ∈ α.support →
        β ∈ ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr v).support → q ∈ β.support →
          p.mode < k + q.mode := by
      intro α p β q hα hp hβ hq
      have hp_mem : p.mode ∈ allModes :=
        Finset.mem_biUnion.mpr ⟨α, hα, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩
      have hq_mem : q.mode ∈ allModes :=
        Finset.mem_biUnion.mpr ⟨β, hβ, Finset.mem_image.mpr ⟨q, hq, rfl⟩⟩
      have hle : p.mode ≤ maxM :=
        Finset.le_max' _ p.mode (Finset.mem_insert_of_mem hp_mem)
      have hge : minM ≤ q.mode :=
        Finset.min'_le _ q.mode (Finset.mem_insert_of_mem hq_mem)
      dsimp only [k]; omega
    let γ₀ : PBWMode Sl2ComplDeg →₀ ℕ :=
      α₀ - Finsupp.single ⟨.fDeg, n₀⟩ 1 + Finsupp.single ⟨.hDeg, k + n₀⟩ 1
    have hα₀_supp : α₀ ∈ ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr v).support :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hα₀_SRH).1).1).1
    have hα₀_R : fLen α₀ = R_max :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hα₀_SRH).1).2
    have hα₀_H : hLen α₀ = H_max := (Finset.mem_filter.mp hα₀_SRH).2
    have hR_pos : 0 < R_max := by
      rw [← hα₀_R]
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hα₀_SRH).1).1).2
    have hα₀_split := finsupp_eq_sub_add_single α₀ ⟨.fDeg, n₀⟩ hp₀_supp
    have hγ₀_f : fLen γ₀ + 1 = R_max := by
      have h1 := congrArg fLen hα₀_split
      rw [fLen_add, fLen_single] at h1
      simp only [↓reduceIte] at h1
      dsimp only [γ₀]; rw [fLen_add, fLen_single]; simp; omega
    have hγ₀_h : hLen γ₀ = H_max + 1 := by
      have h1 := congrArg hLen hα₀_split
      rw [hLen_add, hLen_single] at h1
      simp only [reduceCtorEq, ↓reduceIte, add_zero] at h1
      dsimp only [γ₀]; rw [hLen_add, hLen_single, ← h1, hα₀_H]; simp
    have hact0 :
        (UniversalEnvelopingAlgebra.ι ℂ (eLoop Φ hΦ hΦs k) -
            algebraMap ℂ (UniversalEnvelopingAlgebra ℂ (AffineSl2 Φ hΦ hΦs))
              (φ (LaurentPolynomial.T k))) • v = 0 :=
      shifted_eLoop_smul_eq_zero_of_mem_whittakerSpace Φ hΦ hΦs φ kDot k hv
    have hcoord0 := congrArg (fun u ↦ ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr u) γ₀) hact0
    rw [map_zero, Finsupp.zero_apply] at hcoord0
    conv_lhs at hcoord0 => rw [eq_sum_affineSl2PBWBasis Φ hΦ hΦs φ kDot v]
    rw [uea_finset_smul_sum, repr_sum, finsupp_finset_sum_apply] at hcoord0
    simp_rw [← complex_smul_uea_comm] at hcoord0
    have hterm_α : ∀ α ∈ ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr v).support,
        ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr
          (((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr v α) •
            ((UniversalEnvelopingAlgebra.ι ℂ (eLoop Φ hΦ hΦs k) -
                algebraMap ℂ (UniversalEnvelopingAlgebra ℂ (AffineSl2 Φ hΦ hΦs))
                  (φ (LaurentPolynomial.T k))) •
              affineSl2PBWBasis Φ hΦ hΦs φ kDot α))) γ₀ =
          if α = α₀ then
            (affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr v α₀ * (α₀ ⟨.fDeg, n₀⟩ : ℂ)
          else 0 := by
      intro α hα
      rw [repr_smul_complex, Finsupp.smul_apply, smul_eq_mul]
      by_cases hαeq : α = α₀
      · subst hαeq
        simp only [↓reduceIte]
        congr 1
        exact coeff_promoted_fMode_of_unique Φ hΦ hΦs φ kDot α k n₀
          (fun n _ hn_eq ↦ by omega)
      · simp only [hαeq, ↓reduceIte]
        by_contra hne0
        have hγ₀_mem := Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hne0)
        have hspec := shifted_eLoop_smul_pbwBasis_spec Φ hΦ hΦs φ kDot α k γ₀ hγ₀_mem
        have hα_f_le : fLen α ≤ R_max := by
          by_cases hf0 : 0 < fLen α
          · exact Finset.le_sup (Finset.mem_filter.mpr ⟨hα, hf0⟩)
          · omega
        by_cases hf_eq : fLen α = R_max - 1
        · obtain ⟨_, hmem_h⟩ := hspec.2.1 (by omega)
          have hkn₀_in_γ₀ : ⟨.hDeg, k + n₀⟩ ∈ γ₀.support := by
            rw [Finsupp.mem_support_iff]; dsimp only [γ₀]; simp
          exact lt_irrefl _
            (hk_gt α ⟨.hDeg, k + n₀⟩ α₀ ⟨.fDeg, n₀⟩ hα (hmem_h (k + n₀) hkn₀_in_γ₀)
              hα₀_supp hp₀_supp)
        · have hfα_R : fLen α = R_max := by have := hspec.1.1; omega
          have hα_SR : α ∈ S_R :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hα, by omega⟩, hfα_R⟩
          have hhα_le : hLen α ≤ H_max := Finset.le_sup hα_SR
          obtain ⟨hh_le, hex_n⟩ := hspec.2.2 (by omega)
          have hα_SRH : α ∈ S_RH := Finset.mem_filter.mpr ⟨hα_SR, by omega⟩
          obtain ⟨n, hn_mem_α, hγ₀_eq⟩ := hex_n (by omega)
          have hkn_in_γ₀ : 1 ≤ γ₀ ⟨.hDeg, k + n⟩ := by rw [hγ₀_eq]; simp
          by_cases hnn₀ : n = n₀
          · subst hnn₀
            apply hαeq
            have heq_f : α - Finsupp.single ⟨.fDeg, n₀⟩ 1 = α₀ - Finsupp.single ⟨.fDeg, n₀⟩ 1 := by
              ext p
              have hval := congrArg (fun f : PBWMode Sl2ComplDeg →₀ ℕ ↦ f p) hγ₀_eq
              dsimp only [γ₀] at hval
              simp only [Finsupp.coe_add, Pi.add_apply] at hval
              omega
            ext p
            have h1 := congrArg (fun f : PBWMode Sl2ComplDeg →₀ ℕ ↦ f p) heq_f
            simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply] at h1
            by_cases hp : ⟨.fDeg, n₀⟩ = p
            · subst hp
              have hp1 : 1 ≤ α ⟨.fDeg, n₀⟩ :=
                Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hn_mem_α)
              have hp2 : 1 ≤ α₀ ⟨.fDeg, n₀⟩ :=
                Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp₀_supp)
              simp at h1; omega
            · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp] at h1; exact h1
          · have hkn_ne : (⟨.hDeg, k + n₀⟩ : PBWMode Sl2ComplDeg) ≠ ⟨.hDeg, k + n⟩ := fun h ↦ by
              have hm := congrArg PBWMode.mode h; dsimp at hm; exact hnn₀ (by omega)
            have hfn_ne : (⟨.fDeg, n₀⟩ : PBWMode Sl2ComplDeg) ≠ ⟨.hDeg, k + n⟩ := fun h ↦ by
              cases h
            have hα₀_kn : 1 ≤ α₀ ⟨.hDeg, k + n⟩ := by
              dsimp only [γ₀] at hkn_in_γ₀
              simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
                Finsupp.single_apply, hkn_ne, hfn_ne, ↓reduceIte, add_zero, tsub_zero] at hkn_in_γ₀
              exact hkn_in_γ₀
            have hkn_lt := hk_gt α₀ ⟨.hDeg, k + n⟩ α ⟨.fDeg, n⟩ hα₀_supp
              (Finsupp.mem_support_iff.mpr (by omega)) hα hn_mem_α
            exact lt_irrefl _ hkn_lt
    rw [Finset.sum_congr rfl hterm_α,
      Finset.sum_ite_eq' ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr v).support α₀] at hcoord0
    simp only [hα₀_supp, ↓reduceIte] at hcoord0
    exact mul_ne_zero (Finsupp.mem_support_iff.mp hα₀_supp)
      (by exact_mod_cast Finsupp.mem_support_iff.mp hp₀_supp) hcoord0
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    rw [eq_sum_affineSl2PBWBasis Φ hΦ hΦs φ kDot v]
    refine Submodule.sum_mem _ fun α hα ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, ?_, rfl⟩)
    by_contra hne0
    have hmem : α ∈ S_pos := Finset.mem_filter.mpr ⟨hα, Nat.pos_of_ne_zero hne0⟩
    rw [hS] at hmem; simp at hmem

/-! ### 2. Proposition 5.9: Erratum and Sharp Simplicity Criterion -/

/-- **Proposition 5.9 (Reducible direction, repairing `\label{sl-2}`)**: if $\phi \in
\mathcal{E}$, then the universal Whittaker module $W(\widehat{\mathfrak{sl}_2}, \phi, \dot{k})$ is
not irreducible. -/
theorem not_isIrreducible_affineSl2_of_mem_expPolySubmodule
    {φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ} (hφ : φ ∈ expPolySubmodule) (kDot : ℂ) :
    ¬ LieModule.IsIrreducible ℂ (AffineSl2 Φ hΦ hΦs)
      (UniversalWhittakerModule (affineSl2Subalg Φ hΦ hΦs)
        (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)) := by
  obtain ⟨P, hdeg, hP⟩ := exists_poly_mem_laurentAnn hφ
  have hP_ne : P ≠ 0 := fun h ↦ by simp [h] at hdeg
  refine isReducible_of_whittakerVector_mode_poly (affineSl2Subalg Φ hΦ hΦs)
    (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)
    (isCompl_affineSl2Compl_affineSl2Subalg Φ hΦ hΦs)
    (affineSl2ComplBasis Φ hΦ hΦs) (affineSl2SubalgBasis Φ hΦ hΦs)
    Sl2ComplDeg.hDeg P.natDegree hdeg (fun j ↦ P.coeff j)
    (Polynomial.leadingCoeff_ne_zero.mpr hP_ne) ?_
  intro y
  induction y using affineSl2Subalg_induction with
  | h0 =>
    rw [WhittakerFunction.apply_zero, ZeroMemClass.coe_zero, zero_lie, zero_smul]
  | hk =>
    rw [← sub_eq_zero, shifted_kCenter_bracket_sub, uea_finset_smul_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← complex_smul_uea_comm, coe_affineSl2ComplBasis_hDeg,
      shifted_kCenter_smul_iota_hLoop_whittakerGen, smul_zero]
  | he k =>
    rw [← sub_eq_zero, shifted_eLoop_bracket_sub, uea_finset_smul_sum]
    have hterm_j : ∀ j ∈ Finset.range (P.natDegree + 1),
        (UniversalEnvelopingAlgebra.ι ℂ (eLoop Φ hΦ hΦs k) -
            algebraMap ℂ (UniversalEnvelopingAlgebra ℂ (AffineSl2 Φ hΦ hΦs))
              (φ (LaurentPolynomial.T k))) •
          (P.coeff j •
            (UniversalEnvelopingAlgebra.ι ℂ
              ((affineSl2ComplBasis Φ hΦ hΦs ⟨.hDeg, (j : ℤ)⟩ : AffineSl2 Φ hΦ hΦs)) •
              whittakerGen (affineSl2Subalg Φ hΦ hΦs)
                (affineSl2WhittakerFun Φ hΦ hΦs φ kDot))) =
          (P.coeff j * ((-2 : ℂ) * φ (LaurentPolynomial.T (k + (j : ℤ))))) •
            whittakerGen (affineSl2Subalg Φ hΦ hΦs)
              (affineSl2WhittakerFun Φ hΦ hΦs φ kDot) := by
      intro j _
      rw [← complex_smul_uea_comm, coe_affineSl2ComplBasis_hDeg,
        shifted_eLoop_smul_iota_hLoop_whittakerGen, smul_smul]
    rw [Finset.sum_congr rfl hterm_j, ← Finset.sum_smul]
    have hP_toL : Polynomial.toLaurent P =
        ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j • LaurentPolynomial.T (j : ℤ) := by
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.toLaurent_C_mul_T,
        LaurentPolynomial.C_eq_algebraMap, Algebra.smul_def]
    have hsum_eq :
        (∑ j ∈ Finset.range (P.natDegree + 1),
          P.coeff j * ((-2 : ℂ) * φ (LaurentPolynomial.T (k + (j : ℤ))))) =
          (-2 : ℂ) * (laurentAct (Polynomial.toLaurent P) φ) (LaurentPolynomial.T k) := by
      rw [hP_toL]
      induction Finset.range (P.natDegree + 1) using Finset.induction_on with
      | empty => simp
      | insert j s hj ihs =>
        rw [Finset.sum_insert hj, Finset.sum_insert hj, laurentAct_add, laurentAct_smul,
          LinearMap.add_apply, LinearMap.smul_apply, laurentAct_T_apply_T,
          smul_eq_mul, ihs]
        ring
    rw [hsum_eq, mem_laurentAnn_iff.mp hP, LinearMap.zero_apply, mul_zero, zero_smul]
  | hadd y₁ y₂ ih₁ ih₂ => exact generic_whittaker_hadd ih₁ ih₂
  | hsmul c y₁ ih => exact generic_whittaker_hsmul c ih

/-- **Explicit counterexample to Proposition 5.9**: at $\phi = 0 \in \mathcal{E}$
with the canonical nondegenerate trace form `sl2TraceForm` and any central charge $\dot{k} \in
\mathbb{C}$, the universal Whittaker module $W(\widehat{\mathfrak{sl}_2}, 0, \dot{k})$ is
reducible. -/
theorem not_isIrreducible_affineSl2_at_zero (kDot : ℂ) :
    ¬ LieModule.IsIrreducible ℂ
      (AffineSl2 sl2TraceForm sl2TraceForm_lieInvariant sl2TraceForm_isSymm)
      (UniversalWhittakerModule
        (affineSl2Subalg sl2TraceForm sl2TraceForm_lieInvariant sl2TraceForm_isSymm)
        (affineSl2WhittakerFun sl2TraceForm sl2TraceForm_lieInvariant sl2TraceForm_isSymm
          0 kDot)) :=
  not_isIrreducible_affineSl2_of_mem_expPolySubmodule
    sl2TraceForm sl2TraceForm_lieInvariant sl2TraceForm_isSymm
    (expPolySubmodule.zero_mem) kDot

private noncomputable def diffMode (α β₀ : PBWMode Sl2ComplDeg →₀ ℕ) : ℤ :=
  ((α - β₀).support.image PBWMode.mode).min.getD 0

private lemma diffMode_single_hDeg (m : ℤ) :
    diffMode (Finsupp.single (⟨.hDeg, m⟩ : PBWMode Sl2ComplDeg) 1) 0 = m := by
  classical
  simp [diffMode]
  rfl

private lemma diffMode_of_eq_add_single {α β₀ : PBWMode Sl2ComplDeg →₀ ℕ} {p : PBWMode Sl2ComplDeg}
    (h1 : α = β₀ + Finsupp.single p 1) : diffMode α β₀ = p.mode := by
  classical
  have hdiff : α - β₀ = Finsupp.single p 1 := by rw [h1]; ext q; simp
  simp [diffMode, hdiff]
  rfl

private noncomputable def sl2WhittakerPoly
    (S_top : Finset (PBWMode Sl2ComplDeg →₀ ℕ))
    (coeffV : (PBWMode Sl2ComplDeg →₀ ℕ) → ℂ)
    (β₀ : PBWMode Sl2ComplDeg →₀ ℕ) : ℂ[T;T⁻¹] :=
  ∑ α ∈ S_top,
    if α = β₀ + Finsupp.single ⟨.hDeg, diffMode α β₀⟩ 1 then
      (coeffV α * (α ⟨.hDeg, diffMode α β₀⟩ : ℂ)) • LaurentPolynomial.T (diffMode α β₀)
    else 0

private lemma sl2WhittakerPoly_ne_zero
    (S_top : Finset (PBWMode Sl2ComplDeg →₀ ℕ))
    (coeffV : (PBWMode Sl2ComplDeg →₀ ℕ) → ℂ)
    {α₁ β₀ : PBWMode Sl2ComplDeg →₀ ℕ} {m₀ : ℤ}
    (hα₁_top : α₁ ∈ S_top) (hc0 : coeffV α₁ ≠ 0) (hp0 : α₁ ⟨.hDeg, m₀⟩ ≠ 0)
    (hα₁_split : α₁ = β₀ + Finsupp.single ⟨.hDeg, m₀⟩ 1) :
    sl2WhittakerPoly S_top coeffV β₀ ≠ 0 := by
  intro hF0
  have hcoeff_m₀ := congrArg (fun f : ℂ[T;T⁻¹] ↦ f.coeff m₀) hF0
  have hzero_coeff : (0 : ℂ[T;T⁻¹]).coeff m₀ = 0 := by simp
  rw [hzero_coeff] at hcoeff_m₀
  have hsum_fn : ∀ (s : Finset (PBWMode Sl2ComplDeg →₀ ℕ))
      (g : (PBWMode Sl2ComplDeg →₀ ℕ) → ℂ[T;T⁻¹]),
      (∑ α ∈ s, g α).coeff m₀ = ∑ α ∈ s, (g α).coeff m₀ := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ihs => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ihs]; rfl
  dsimp only [sl2WhittakerPoly] at hcoeff_m₀
  rw [hsum_fn, Finset.sum_eq_single α₁] at hcoeff_m₀
  · have hm₁ : diffMode α₁ β₀ = m₀ := diffMode_of_eq_add_single hα₁_split
    have hform₁ : α₁ = β₀ + Finsupp.single ⟨.hDeg, diffMode α₁ β₀⟩ 1 := by
      rw [hm₁]; exact hα₁_split
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hform₁ h, laurent_smul_T_coeff, hm₁,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hcoeff_m₀
    exact mul_ne_zero hc0 (by exact_mod_cast hp0) hcoeff_m₀
  · intro α _ hα_ne1
    split_ifs with hform
    · rw [laurent_smul_T_coeff]
      split_ifs with hm_eq
      · exfalso; apply hα_ne1; rw [hform, hm_eq, ← hα₁_split]
      · rfl
    · simp
  · intro hnot; exact absurd hα₁_top hnot

private lemma repr_shifted_hOnly_apply (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ)
    {α : PBWMode Sl2ComplDeg →₀ ℕ} (hαf : fLen α = 0) (k : ℤ)
    (β₀ : PBWMode Sl2ComplDeg →₀ ℕ) (hβ₀_ge : lth α ≤ lth β₀ + 1) :
    ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr
      ((UniversalEnvelopingAlgebra.ι ℂ (eLoop Φ hΦ hΦs k) -
          algebraMap ℂ (UniversalEnvelopingAlgebra ℂ (AffineSl2 Φ hΦ hΦs))
            (φ (LaurentPolynomial.T k))) •
        affineSl2PBWBasis Φ hΦ hΦs φ kDot α)) β₀ =
      (-2 : ℂ) * ∑ p ∈ α.support,
        ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr
          (((α p : ℂ) * φ (LaurentPolynomial.T (k + p.mode))) •
            affineSl2PBWBasis Φ hΦ hΦs φ kDot (α - Finsupp.single p 1))) β₀ := by
  obtain ⟨err, herr_lt, heq⟩ :=
    shifted_eLoop_smul_pbwBasis_hOnly Φ hΦ hΦs φ kDot hαf k
  rw [heq, generic_basis_repr_add_apply, generic_basis_repr_smul, generic_basis_repr_sum_apply]
  have herr_β₀ : ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr err) β₀ = 0 := by
    by_contra hne
    have := herr_lt β₀ (Finsupp.mem_support_iff.mpr hne)
    omega
  rw [herr_β₀, add_zero]

/-- **Proposition 5.9 (Irreducible direction, inclusion)**: if $\phi \notin \mathcal{E}$, then
$W(\widehat{\mathfrak{sl}_2}, \phi, \dot{k})_\phi \le \mathbb{C} w_\phi$. -/
theorem whittakerSpace_affineSl2_le_span_of_notMem_expPolySubmodule
    {φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ} (hφ : φ ∉ expPolySubmodule) (kDot : ℂ) :
    whittakerSpace (affineSl2Subalg Φ hΦ hΦs) (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)
        (UniversalWhittakerModule (affineSl2Subalg Φ hΦ hΦs)
          (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)) ≤
      Submodule.span ℂ
        {whittakerGen (affineSl2Subalg Φ hΦ hΦs)
          (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)} := by
  classical
  intro v hv
  have hv_h : v ∈ affineSl2HSpan Φ hΦ hΦs φ kDot :=
    whittakerSpace_affineSl2_subset_hSpan Φ hΦ hΦs φ kDot hv
  have hf_zero : ∀ α ∈ ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr v).support, fLen α = 0 := by
    have hall : ∀ u ∈ affineSl2HSpan Φ hΦ hΦs φ kDot,
        ∀ α ∈ ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr u).support, fLen α = 0 := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨β, hβf, rfl⟩
        intro α hα
        change α ∈ ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr
          (affineSl2PBWBasis Φ hΦ hΦs φ kDot β)).support at hα
        rw [Module.Basis.repr_self, Finsupp.support_single (b := (1 : ℂ)),
          Finset.mem_singleton] at hα
        · exact hα ▸ hβf
        · exact one_ne_zero
      | zero => simp
      | add _ _ _ _ ih1 ih2 =>
        intro α hα
        rw [repr_add] at hα
        rcases Finset.mem_union.mp (Finsupp.support_add hα) with h1 | h2
        · exact ih1 α h1
        · exact ih2 α h2
      | smul c _ _ ih =>
        intro α hα
        rw [repr_smul_complex] at hα
        exact ih α (Finsupp.support_smul hα)
    exact hall v hv_h
  let S_nonscalar := ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr v).support.erase 0
  by_cases hS : S_nonscalar.Nonempty
  · exfalso
    let L_max : ℕ := S_nonscalar.sup lth
    let S_top := S_nonscalar.filter (fun α ↦ lth α = L_max)
    have hStop : S_top.Nonempty := by
      obtain ⟨α, hα, hαeq⟩ := Finset.exists_mem_eq_sup S_nonscalar hS lth
      exact ⟨α, Finset.mem_filter.mpr ⟨hα, hαeq.symm⟩⟩
    obtain ⟨α₁, hα₁_top, _⟩ := exists_pbwGt_max_of_nonempty hStop
    have hα₁_ns : α₁ ∈ S_nonscalar := (Finset.mem_filter.mp hα₁_top).1
    have hα₁_supp : α₁ ∈ ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr v).support :=
      (Finset.mem_erase.mp hα₁_ns).2
    have hα₁_ne0 : α₁ ≠ 0 := (Finset.mem_erase.mp hα₁_ns).1
    have hα₁_L : lth α₁ = L_max := (Finset.mem_filter.mp hα₁_top).2
    have hL_pos : 1 ≤ L_max := Nat.pos_of_ne_zero fun h0 ↦ hα₁_ne0
      (eq_zero_of_lth_eq_zero (by omega))
    have hα₁_supp_ne : α₁.support.Nonempty := Finsupp.support_nonempty_iff.mpr hα₁_ne0
    let mModes : Finset ℤ := α₁.support.image PBWMode.mode
    have hmModes : mModes.Nonempty := hα₁_supp_ne.image _
    let m₀ : ℤ := mModes.min' hmModes
    obtain ⟨p₀, hp₀_supp, hp₀_mode⟩ := Finset.mem_image.mp (Finset.min'_mem mModes hmModes)
    have hp₀_deg : p₀.deg = .hDeg := by
      cases h : p₀.deg
      · have hf0 := hf_zero α₁ hα₁_supp
        have hle := le_fLen_of_fDeg (α := α₁) h
        have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp₀_supp)
        omega
      · rfl
    have hp₀_eq : p₀ = ⟨.hDeg, m₀⟩ := PBWMode.ext hp₀_deg hp₀_mode
    rw [hp₀_eq] at hp₀_supp
    let β₀ : PBWMode Sl2ComplDeg →₀ ℕ := α₁ - Finsupp.single ⟨.hDeg, m₀⟩ 1
    have hα₁_split := finsupp_eq_sub_add_single α₁ ⟨.hDeg, m₀⟩ hp₀_supp
    have hβ₀_L : lth β₀ = L_max - 1 := by
      have h1 := congrArg lth hα₁_split
      rw [lth_add, lth_single] at h1
      change lth α₁ = lth β₀ + 1 at h1
      omega
    let F_poly : ℂ[T;T⁻¹] :=
      sl2WhittakerPoly S_top ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr v) β₀
    have hact_eq : ∀ k : ℤ,
        ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr
          ((UniversalEnvelopingAlgebra.ι ℂ (eLoop Φ hΦ hΦs k) -
              algebraMap ℂ (UniversalEnvelopingAlgebra ℂ (AffineSl2 Φ hΦ hΦs))
                (φ (LaurentPolynomial.T k))) • v)) β₀ =
          (-2 : ℂ) * (laurentAct F_poly φ) (LaurentPolynomial.T k) := by
      intro k
      conv_lhs => rw [eq_sum_affineSl2PBWBasis Φ hΦ hΦs φ kDot v]
      rw [uea_finset_smul_sum, repr_sum, finsupp_finset_sum_apply]
      simp_rw [← complex_smul_uea_comm]
      have hterm_v : ∀ α ∈ ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr v).support,
          ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr
            (((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr v α) •
              ((UniversalEnvelopingAlgebra.ι ℂ (eLoop Φ hΦ hΦs k) -
                  algebraMap ℂ (UniversalEnvelopingAlgebra ℂ (AffineSl2 Φ hΦ hΦs))
                    (φ (LaurentPolynomial.T k))) •
                affineSl2PBWBasis Φ hΦ hΦs φ kDot α))) β₀ =
            (-2 : ℂ) *
              (if α ∈ S_top then
                if α = β₀ + Finsupp.single ⟨.hDeg, diffMode α β₀⟩ 1 then
                  (affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr v α *
                    (α ⟨.hDeg, diffMode α β₀⟩ : ℂ) *
                    φ (LaurentPolynomial.T (k + diffMode α β₀))
                else 0
              else 0) := by
        intro α hα
        rw [generic_basis_repr_smul]
        by_cases hα0 : α = 0
        · subst hα0
          have hS0 : (0 : PBWMode Sl2ComplDeg →₀ ℕ) ∉ S_top := by simp [S_top, S_nonscalar]
          simp only [hS0, ↓reduceIte, mul_zero]
          rw [affineSl2PBWBasis_zero, shifted_eLoop_smul_whittakerGen, LinearEquiv.map_zero,
            Finsupp.coe_zero, Pi.zero_apply, mul_zero]
        · have hα_ns : α ∈ S_nonscalar := Finset.mem_erase.mpr ⟨hα0, hα⟩
          have hα_le : lth α ≤ L_max := Finset.le_sup hα_ns
          rw [repr_shifted_hOnly_apply Φ hΦ hΦs φ kDot (hf_zero α hα) k β₀ (by omega)]
          have hmul_assoc :
              ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr v α) *
                ((-2 : ℂ) * ∑ p ∈ α.support,
                  ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr
                    (((α p : ℂ) * φ (LaurentPolynomial.T (k + p.mode))) •
                      affineSl2PBWBasis Φ hΦ hΦs φ kDot (α - Finsupp.single p 1))) β₀) =
                (-2 : ℂ) * (((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr v α) *
                  ∑ p ∈ α.support,
                    ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr
                      (((α p : ℂ) * φ (LaurentPolynomial.T (k + p.mode))) •
                        affineSl2PBWBasis Φ hΦ hΦs φ kDot (α - Finsupp.single p 1))) β₀) := by ring
          rw [hmul_assoc]
          split_ifs with hα_top hform
          · rw [hsum_basis_single_hDeg (affineSl2PBWBasis Φ hΦ hΦs φ kDot) φ k α β₀
              (diffMode α β₀) hform]
            ring
          · have hsum_0 :
                (∑ p ∈ α.support,
                  ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr
                    (((α p : ℂ) * φ (LaurentPolynomial.T (k + p.mode))) •
                      affineSl2PBWBasis Φ hΦ hΦs φ kDot (α - Finsupp.single p 1))) β₀) = 0 := by
              refine hsum_basis_ne_zero (affineSl2PBWBasis Φ hΦ hΦs φ kDot) φ k α β₀ ?_
              intro p hp hsub
              apply hform
              have h1 : α = β₀ + Finsupp.single p 1 := by
                rw [finsupp_eq_sub_add_single α p hp, hsub]
              have hp_deg : p.deg = .hDeg := by
                cases hd : p.deg
                · have hf0 := hf_zero α hα
                  have hle := le_fLen_of_fDeg (α := α) hd
                  have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
                  omega
                · rfl
              have hm_eq : diffMode α β₀ = p.mode := diffMode_of_eq_add_single h1
              have hp_eq : p = ⟨.hDeg, p.mode⟩ := PBWMode.ext hp_deg rfl
              rw [hm_eq, ← hp_eq]
              exact h1
            rw [hsum_0, mul_zero, mul_zero]
          · have hα_lt : lth α < L_max := by
              have hne : lth α ≠ L_max := fun h ↦ hα_top (Finset.mem_filter.mpr ⟨hα_ns, h⟩)
              omega
            have hsum_0 :
                (∑ p ∈ α.support,
                  ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr
                    (((α p : ℂ) * φ (LaurentPolynomial.T (k + p.mode))) •
                      affineSl2PBWBasis Φ hΦ hΦs φ kDot (α - Finsupp.single p 1))) β₀) = 0 := by
              refine hsum_basis_ne_zero (affineSl2PBWBasis Φ hΦ hΦs φ kDot) φ k α β₀ ?_
              intro p hp hsub
              have h1 : α = β₀ + Finsupp.single p 1 := by
                rw [finsupp_eq_sub_add_single α p hp, hsub]
              have := congrArg lth h1
              rw [lth_add, lth_single] at this
              omega
            rw [hsum_0, mul_zero, mul_zero]
      rw [Finset.sum_congr rfl hterm_v, ← Finset.mul_sum]
      refine congrArg ((-2 : ℂ) * ·) ?_
      have hStop_sub : S_top ⊆ ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr v).support :=
        fun α hα ↦ (Finset.mem_erase.mp (Finset.mem_filter.mp hα).1).2
      rw [← Finset.sum_subset hStop_sub (fun α _ hα_not ↦ by simp [hα_not])]
      rw [Finset.sum_congr rfl (fun α hα ↦
        ite_eq_left_iff.mpr fun hn ↦ absurd hα hn)]
      dsimp only [F_poly, sl2WhittakerPoly]
      exact sum_ite_laurentAct S_top
        (fun α ↦ α = β₀ + Finsupp.single ⟨.hDeg, diffMode α β₀⟩ 1)
        (fun α ↦ (affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr v α *
          (α ⟨.hDeg, diffMode α β₀⟩ : ℂ))
        (fun α ↦ diffMode α β₀) φ k
    have hF_ann : F_poly ∈ laurentAnn φ := by
      rw [mem_laurentAnn_iff]
      apply laurent_dual_ext
      intro k
      rw [LinearMap.zero_apply]
      have hact0 :
          (UniversalEnvelopingAlgebra.ι ℂ (eLoop Φ hΦ hΦs k) -
              algebraMap ℂ (UniversalEnvelopingAlgebra ℂ (AffineSl2 Φ hΦ hΦs))
                (φ (LaurentPolynomial.T k))) • v = 0 :=
        shifted_eLoop_smul_eq_zero_of_mem_whittakerSpace Φ hΦ hΦs φ kDot k hv
      have h0 := hact_eq k
      rw [hact0, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h0
      exact (mul_eq_zero.mp h0.symm).resolve_left (by norm_num)
    have hF_ne0 : F_poly ≠ 0 :=
      sl2WhittakerPoly_ne_zero S_top ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr v)
        hα₁_top (Finsupp.mem_support_iff.mp hα₁_supp)
        (Finsupp.mem_support_iff.mp hp₀_supp) hα₁_split
    exact hφ ((laurentAnn_ne_bot_iff_mem_expPolySubmodule φ).mp
      ((Submodule.ne_bot_iff _).mpr ⟨F_poly, hF_ann, hF_ne0⟩))
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    refine span_whittakerGen_of_support_subset (affineSl2Subalg Φ hΦ hΦs)
      (affineSl2WhittakerFun Φ hΦ hΦs φ kDot) (affineSl2PBWBasis Φ hΦ hΦs φ kDot) 0
      (affineSl2PBWBasis_zero Φ hΦ hΦs φ kDot) fun α hα ↦ ?_
    by_contra hne0
    have hmem : α ∈ S_nonscalar := Finset.mem_erase.mpr ⟨hne0, hα⟩
    rw [hS] at hmem; simp at hmem

/-- **Proposition 5.9 (Irreducible direction, equality, repairing `\label{sl-2}`)**: if
$\phi \notin \mathcal{E}$, then
$W(\widehat{\mathfrak{sl}_2}, \phi, \dot{k})_\phi = \mathbb{C} w_\phi$. -/
theorem whittakerSpace_affineSl2_eq_span_of_notMem_expPolySubmodule
    {φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ} (hφ : φ ∉ expPolySubmodule) (kDot : ℂ) :
    whittakerSpace (affineSl2Subalg Φ hΦ hΦs) (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)
        (UniversalWhittakerModule (affineSl2Subalg Φ hΦ hΦs)
          (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)) =
      Submodule.span ℂ
        {whittakerGen (affineSl2Subalg Φ hΦ hΦs)
          (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)} :=
  le_antisymm (whittakerSpace_affineSl2_le_span_of_notMem_expPolySubmodule Φ hΦ hΦs hφ kDot)
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (whittakerGen_mem_whittakerSpace _ _)))

private lemma pbwRank_lt_of_mem_support_shifted_subalg (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ)
    (α : PBWMode Sl2ComplDeg →₀ ℕ) (y : affineSl2Subalg Φ hΦ hΦs)
    {μ : PBWMode Sl2ComplDeg →₀ ℕ}
    (hμ : μ ∈ ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr
      (⁅(y : AffineSl2 Φ hΦ hΦs), affineSl2PBWBasis Φ hΦ hΦs φ kDot α⁆ -
        (affineSl2WhittakerFun Φ hΦ hΦs φ kDot).apply y •
          affineSl2PBWBasis Φ hΦ hΦs φ kDot α)).support) :
    pbwRank μ < pbwRank α := by
  induction y using affineSl2Subalg_induction generalizing μ with
  | h0 =>
    rw [WhittakerFunction.apply_zero, ZeroMemClass.coe_zero, zero_lie, zero_smul, sub_zero,
      map_zero, Finsupp.support_zero] at hμ
    simp at hμ
  | hk =>
    have hk0 :
        ⁅kCenter Φ hΦ hΦs, affineSl2PBWBasis Φ hΦ hΦs φ kDot α⁆ -
          (affineSl2WhittakerFun Φ hΦ hΦs φ kDot).apply
            ⟨kCenter Φ hΦ hΦs, kCenter_mem_affineSl2Subalg Φ hΦ hΦs⟩ •
            affineSl2PBWBasis Φ hΦ hΦs φ kDot α = 0 := by
      rw [TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket,
        affineSl2PBWBasis_apply, iota_kCenter_smul_pbwMonomial,
        affineSl2WhittakerFun_apply_kCenter, sub_self]
    rw [hk0, map_zero, Finsupp.support_zero] at hμ
    simp at hμ
  | he k =>
    rw [shifted_eLoop_bracket_sub] at hμ
    have hspec := shifted_eLoop_smul_pbwBasis_spec Φ hΦ hΦs φ kDot α k μ hμ
    have hf_le := hspec.1.1
    have hf_ge := hspec.1.2
    have hα_lth := lth_eq_fLen_add_hLen α
    have hμ_lth := lth_eq_fLen_add_hLen μ
    rw [pbwRank_def, pbwRank_def]
    by_cases hf_eq : fLen μ = fLen α
    · have hh_lt := (hspec.2.1 hf_eq).1; omega
    · have hf_1 : fLen μ + 1 = fLen α := by omega
      have hh_le := (hspec.2.2 hf_1).1; omega
  | hadd y₁ y₂ ih₁ ih₂ =>
    rw [generic_shifted_add, generic_basis_repr_add] at hμ
    rcases Finset.mem_union.mp (Finsupp.support_add hμ) with h1 | h2
    · exact ih₁ h1
    · exact ih₂ h2
  | hsmul c y₁ ih =>
    rw [generic_shifted_smul, map_smul] at hμ
    exact ih (Finsupp.support_smul hμ)

private lemma exists_nonzero_mem_whittakerSpace_affineSl2 (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ)
    {M : LieSubmodule ℂ (AffineSl2 Φ hΦ hΦs)
      (UniversalWhittakerModule (affineSl2Subalg Φ hΦ hΦs)
        (affineSl2WhittakerFun Φ hΦ hΦs φ kDot))}
    (hM : M ≠ ⊥) :
    ∃ v ∈ M,
      v ∈ whittakerSpace (affineSl2Subalg Φ hΦ hΦs) (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)
        (UniversalWhittakerModule (affineSl2Subalg Φ hΦ hΦs)
          (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)) ∧
      v ≠ 0 := by
  classical
  let vecRank (u : UniversalWhittakerModule (affineSl2Subalg Φ hΦ hΦs)
      (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)) : ℕ :=
    ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr u).support.sup pbwRank
  have hM' : M.toSubmodule ≠ ⊥ := fun h ↦
    hM (LieSubmodule.toSubmodule_injective (by simpa using h))
  have hex_r : ∃ r : ℕ, ∃ u ∈ M, u ≠ 0 ∧ vecRank u = r := by
    obtain ⟨u₀, hu₀M, hu₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM'
    exact ⟨vecRank u₀, u₀, hu₀M, hu₀0, rfl⟩
  obtain ⟨v, hvM, hv0, hvr⟩ := Nat.find_spec hex_r
  refine ⟨v, hvM, fun x ↦ ?_, hv0⟩
  by_contra hne
  let w := ⁅(x : AffineSl2 Φ hΦ hΦs), v⁆ - (affineSl2WhittakerFun Φ hΦ hΦs φ kDot).apply x • v
  have hw0 : w ≠ 0 := sub_ne_zero.mpr hne
  have hwM : w ∈ M := M.sub_mem (M.lie_mem hvM) (M.smul_mem _ hvM)
  have hrank_lt : vecRank w < vecRank v := by
    have hsupp_w : ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr w).support.Nonempty := by
      rw [Finsupp.support_nonempty_iff, ne_eq, LinearEquiv.map_eq_zero_iff]; exact hw0
    have hrank_v_pos : 0 < vecRank v := by
      have hsupp_v : ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr v).support.Nonempty := by
        rw [Finsupp.support_nonempty_iff, ne_eq, LinearEquiv.map_eq_zero_iff]; exact hv0
      obtain ⟨α, hα⟩ := hsupp_v
      by_cases hα0 : α = 0
      · subst hα0
        by_cases hother : ∃ β ∈ ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr v).support, β ≠ 0
        · obtain ⟨β, hβ, hβ0⟩ := hother
          have hβ_pos : 0 < pbwRank β := by
            rw [pbwRank_def]
            have hl_pos : 0 < lth β := Nat.pos_of_ne_zero fun hl ↦ hβ0 (eq_zero_of_lth_eq_zero hl)
            omega
          exact lt_of_lt_of_le hβ_pos (Finset.le_sup hβ)
        · push Not at hother
          have hv_only0 : v = ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr v 0) •
              affineSl2PBWBasis Φ hΦ hΦs φ kDot 0 := by
            conv_lhs => rw [eq_sum_affineSl2PBWBasis Φ hΦ hΦs φ kDot v]
            exact Finset.sum_eq_single 0 (fun β hβ hβ0 ↦ absurd (hother β hβ) hβ0)
              (fun hnot ↦ absurd hα hnot)
          have hw_is_0 : w = 0 := by
            dsimp only [w]
            rw [hv_only0, lie_smul, smul_comm, ← smul_sub, affineSl2PBWBasis_zero,
              whittakerGen_mem_whittakerSpace _ _ x, sub_self, smul_zero]
          exact absurd hw_is_0 hw0
      · have hα_pos : 0 < pbwRank α := by
          rw [pbwRank_def]
          have hl_pos : 0 < lth α := Nat.pos_of_ne_zero fun hl ↦ hα0 (eq_zero_of_lth_eq_zero hl)
          omega
        exact lt_of_lt_of_le hα_pos (Finset.le_sup hα)
    rw [Finset.sup_lt_iff hrank_v_pos]
    intro β hβ
    have hw_eq := shifted_sub_eq_sum_basis Φ hΦ hΦs φ kDot x v
    change w = _ at hw_eq
    rw [hw_eq, repr_sum] at hβ
    obtain ⟨α, hα, hβ_α⟩ := mem_support_finset_sum hβ
    rw [repr_smul_complex] at hβ_α
    exact lt_of_lt_of_le
      (pbwRank_lt_of_mem_support_shifted_subalg Φ hΦ hΦs φ kDot α x (Finsupp.support_smul hβ_α))
      (Finset.le_sup hα)
  exact Nat.find_min hex_r (hvr ▸ hrank_lt) ⟨w, hwM, hw0, rfl⟩

/-- **Proposition 5.9 (`\label{sl-2}`, sharp repaired theorem)**: for any $\phi \in
\mathcal{A}^*$ and $\dot{k} \in \mathbb{C}$, the universal Whittaker module
$W(\widehat{\mathfrak{sl}_2}, \phi, \dot{k})$ is an irreducible $\widehat{\mathfrak{sl}_2}$-module
if and only if $\phi \notin \mathcal{E}$. -/
theorem isIrreducible_universalWhittakerModule_affineSl2_iff
    (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ) :
    LieModule.IsIrreducible ℂ (AffineSl2 Φ hΦ hΦs)
      (UniversalWhittakerModule (affineSl2Subalg Φ hΦ hΦs)
        (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)) ↔
      φ ∉ expPolySubmodule := by
  constructor
  · intro hirr hφ
    exact not_isIrreducible_affineSl2_of_mem_expPolySubmodule Φ hΦ hΦs hφ kDot hirr
  · intro hφ
    have hwφ0 := whittakerGen_affineSl2_ne_zero Φ hΦ hΦs φ kDot
    have hgen := lieSpan_whittakerGen_eq_top (affineSl2Subalg Φ hΦ hΦs)
      (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)
    have hspan := whittakerSpace_affineSl2_le_span_of_notMem_expPolySubmodule Φ hΦ hΦs hφ kDot
    have : Nontrivial (UniversalWhittakerModule (affineSl2Subalg Φ hΦ hΦs)
        (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)) :=
      ⟨⟨whittakerGen _ _, 0, hwφ0⟩⟩
    refine LieModule.IsIrreducible.mk fun M hM ↦ ?_
    obtain ⟨v, hvM, hvψ, hv0⟩ := exists_nonzero_mem_whittakerSpace_affineSl2 Φ hΦ hΦs φ kDot hM
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hspan hvψ)
    have hc0 : c ≠ 0 := fun hc ↦ hv0 (by simp [hc])
    have hwφM : whittakerGen (affineSl2Subalg Φ hΦ hΦs)
        (affineSl2WhittakerFun Φ hΦ hΦs φ kDot) ∈ M := by
      have hsmul : c⁻¹ • (c • whittakerGen (affineSl2Subalg Φ hΦ hΦs)
          (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)) ∈ M := M.smul_mem c⁻¹ hvM
      simpa [inv_smul_smul₀ hc0] using hsmul
    rw [eq_top_iff, ← hgen]
    exact LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr hwφM)

/-- **Proposition 5.9 (`\label{sl-2}`, enveloping algebra version)**:
$W(\widehat{\mathfrak{sl}_2}, \phi, \dot{k})$ is a simple
$\mathrm{U}(\widehat{\mathfrak{sl}_2})$-module if and only if $\phi \notin \mathcal{E}$. -/
theorem isSimpleModule_universalWhittakerModule_affineSl2_iff
    (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ) :
    (let _ : Module (UniversalEnvelopingAlgebra ℂ (AffineSl2 Φ hΦ hΦs))
        (UniversalWhittakerModule (affineSl2Subalg Φ hΦ hΦs)
          (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)) :=
      TauCeti.UniversalEnvelopingAlgebra.asModule ℂ _ _;
     IsSimpleModule (UniversalEnvelopingAlgebra ℂ (AffineSl2 Φ hΦ hΦs))
       (UniversalWhittakerModule (affineSl2Subalg Φ hΦ hΦs)
         (affineSl2WhittakerFun Φ hΦ hΦs φ kDot))) ↔
      φ ∉ expPolySubmodule := by
  let L := AffineSl2 Φ hΦ hΦs
  let V := UniversalWhittakerModule (affineSl2Subalg Φ hΦ hΦs)
    (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)
  dsimp only
  rw [← @TauCeti.UniversalEnvelopingAlgebra.isIrreducible_iff_isSimpleModule ℂ L V
    _ _ _ _ _ (TauCeti.UniversalEnvelopingAlgebra.asModule ℂ L V)
    (TauCeti.UniversalEnvelopingAlgebra.isScalarTower_asModule ℂ L V) _
    (TauCeti.UniversalEnvelopingAlgebra.asModule_ι_smul ℂ L V)]
  exact isIrreducible_universalWhittakerModule_affineSl2_iff Φ hΦ hΦs φ kDot

end AffineSl2Setup

/-- **Refutation of the literal statement of Proposition 5.9** (`\label{sl-2}`,
`Whittaker-mod-Li-Tan-Wang.tex:1251`, `arXiv:2509.24574v1`): under all standing hypotheses
(a nondegenerate invariant symmetric bilinear form on $\mathfrak{sl}_2(\mathbb{C})$ and arbitrary
$\phi \in \mathcal{A}^*$, $\dot{k} \in \mathbb{C}$), simplicity fails at $\phi = 0 \in
\mathcal{E}$. -/
theorem not_prop_sl2_literal :
    ¬ (∀ (Φ : LinearMap.BilinForm ℂ Sl2) (hΦ : Φ.lieInvariant Sl2) (hΦs : Φ.IsSymm),
      (∀ x : Sl2, (∀ y : Sl2, Φ x y = 0) → x = 0) →
      ∀ (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ),
        LieModule.IsIrreducible ℂ (AffineSl2 Φ hΦ hΦs)
          (UniversalWhittakerModule (affineSl2Subalg Φ hΦ hΦs)
            (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)) ↔
          φ ∈ expPolySubmodule) := by
  intro hlit
  have hirr := (hlit sl2TraceForm sl2TraceForm_lieInvariant sl2TraceForm_isSymm
    sl2TraceForm_nondegenerate 0 0).mpr expPolySubmodule.zero_mem
  exact not_isIrreducible_affineSl2_at_zero 0 hirr

/-- **Refutation of the literal statement of Proposition 5.9 (`\label{sl-2}`,
$\mathrm{U}(\widehat{\mathfrak{sl}_2})$-module version)** (`Whittaker-mod-Li-Tan-Wang.tex:1251`,
`arXiv:2509.24574v1`). -/
theorem not_prop_sl2_literal_isSimpleModule :
    ¬ (∀ (Φ : LinearMap.BilinForm ℂ Sl2) (hΦ : Φ.lieInvariant Sl2) (hΦs : Φ.IsSymm),
      (∀ x : Sl2, (∀ y : Sl2, Φ x y = 0) → x = 0) →
      ∀ (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ),
        (let _ : Module (UniversalEnvelopingAlgebra ℂ (AffineSl2 Φ hΦ hΦs))
            (UniversalWhittakerModule (affineSl2Subalg Φ hΦ hΦs)
              (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)) :=
          TauCeti.UniversalEnvelopingAlgebra.asModule ℂ _ _;
         IsSimpleModule (UniversalEnvelopingAlgebra ℂ (AffineSl2 Φ hΦ hΦs))
           (UniversalWhittakerModule (affineSl2Subalg Φ hΦ hΦs)
             (affineSl2WhittakerFun Φ hΦ hΦs φ kDot))) ↔
          φ ∈ expPolySubmodule) := by
  intro hlit
  have hsimp := (hlit sl2TraceForm sl2TraceForm_lieInvariant sl2TraceForm_isSymm
    sl2TraceForm_nondegenerate 0 0).mpr expPolySubmodule.zero_mem
  have hirr : LieModule.IsIrreducible ℂ
      (AffineSl2 sl2TraceForm sl2TraceForm_lieInvariant sl2TraceForm_isSymm)
      (UniversalWhittakerModule
        (affineSl2Subalg sl2TraceForm sl2TraceForm_lieInvariant sl2TraceForm_isSymm)
        (affineSl2WhittakerFun sl2TraceForm sl2TraceForm_lieInvariant sl2TraceForm_isSymm
          0 0)) := by
    let L := AffineSl2 sl2TraceForm sl2TraceForm_lieInvariant sl2TraceForm_isSymm
    let V := UniversalWhittakerModule
      (affineSl2Subalg sl2TraceForm sl2TraceForm_lieInvariant sl2TraceForm_isSymm)
      (affineSl2WhittakerFun sl2TraceForm sl2TraceForm_lieInvariant sl2TraceForm_isSymm 0 0)
    exact (@TauCeti.UniversalEnvelopingAlgebra.isIrreducible_iff_isSimpleModule ℂ L V
      _ _ _ _ _ (TauCeti.UniversalEnvelopingAlgebra.asModule ℂ L V)
      (TauCeti.UniversalEnvelopingAlgebra.isScalarTower_asModule ℂ L V) _
      (TauCeti.UniversalEnvelopingAlgebra.asModule_ι_smul ℂ L V)).mpr hsimp
  exact not_isIrreducible_affineSl2_at_zero 0 hirr

end Papers.arxiv_2509_24574
