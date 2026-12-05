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

public import Papers.arxiv_2509_24574.AffineSl2
public import TauCeti.Algebra.Lie.SemiDirect.Basic

/-!
# Refutation of Remark 5.10 for the Affine Kac--Moody Algebra $\widetilde{\mathfrak{sl}_2}$

Formalization and refutation of **Remark 5.10** (lines 1255–1266) of:

* Zhiqiang Li, Shaobin Tan, Qing Wang, *Whittaker modules over the loop Virasoro algebra*,
  `arXiv:2509.24574v1`,

for the extended affine Kac--Moody Lie algebra $\widetilde{\mathfrak{sl}_2} =
\widehat{\mathfrak{sl}_2} \oplus \mathbb{C}\mathbf{d}$ and its universal Whittaker modules
$W(\widetilde{\mathfrak{sl}_2}, \phi, \dot{k})$ under standard Lean axioms.

Remark 5.10 asserts that $W(\widetilde{\mathfrak{sl}_2}, \phi, \dot{k})$ is simple if and only
if $\phi \in \mathcal{E}$. In reality, **both** the literal claim ($\iff \phi \in \mathcal{E}$)
and the flipped claim ($\iff \phi \notin \mathcal{E}$) are false:

1. At $\phi = 0 \in \mathcal{E}$, $\mathbf{d} w_0$ is a non-scalar Whittaker vector generating a
   proper submodule not containing $w_0$, so $W(\widetilde{\mathfrak{sl}_2}, 0, \dot{k})$ is
   reducible (`not_isIrreducible_affineSl2Ext_at_zero`, refuting the literal claim in
   `not_remark_affineSl2Ext_literal` and `not_remark_affineSl2Ext_literal_isSimpleModule`).
2. At $\phi = \mathrm{expTailDual} \notin \mathcal{E}$ defined by $\phi(t^n) = (n!)^{-1}$ for
   $n \ge 0$ and $0$ for $n < 0$, $(2\mathbf{d} - \mathrm{h} \otimes t^{-1}) w_\phi$ is a
   non-scalar Whittaker vector generating a proper submodule not containing $w_\phi$, so
   $W(\widetilde{\mathfrak{sl}_2}, \mathrm{expTailDual}, \dot{k})$ is also reducible
   (`not_isIrreducible_affineSl2Ext_at_expTailDual`, refuting the flipped claim in
   `not_remark_affineSl2Ext_flipped` and `not_remark_affineSl2Ext_flipped_isSimpleModule`).
-/

public section

namespace Papers.arxiv_2509_24574

open TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct LaurentPolynomial

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Generic Polymorphic Helpers -/

section GenericHelpers

private lemma generic_repr_add_apply {ι V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis ι ℂ V) (v₁ v₂ : V) (β : ι) :
    b.repr (v₁ + v₂) β = b.repr v₁ β + b.repr v₂ β := by rw [map_add, Finsupp.add_apply]

private lemma generic_repr_sub_apply {ι V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis ι ℂ V) (v₁ v₂ : V) (β : ι) :
    b.repr (v₁ - v₂) β = b.repr v₁ β - b.repr v₂ β := by rw [map_sub, Finsupp.sub_apply]

private lemma generic_repr_smul_apply {ι V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis ι ℂ V) (c : ℂ) (v : V) (β : ι) :
    b.repr (c • v) β = c * b.repr v β := by rw [map_smul, Finsupp.smul_apply, smul_eq_mul]

private lemma generic_repr_self_eq_one {ι V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis ι ℂ V) (α : ι) : b.repr (b α) α = 1 := by
  rw [b.repr_self, Finsupp.single_eq_same]

private lemma generic_repr_self_eq_zero {ι V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis ι ℂ V) {α β : ι} (h : α ≠ β) : b.repr (b α) β = 0 := by
  classical
  rw [b.repr_self, Finsupp.single_apply, ite_eq_right_iff.mpr fun hab ↦ absurd hab h]

private lemma generic_pairwise_perm_eq {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise (· ≤ ·) → l₂.Pairwise (· ≤ ·) → l₁.Perm l₂ → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => absurd h.length_eq (by simp)
  | _ :: _, [], _, _, h => absurd h.length_eq (by simp)
  | a :: l₁, b :: l₂, hp₁, hp₂, hperm => by
    have hab : a = b := le_antisymm
      ((List.mem_cons.mp (hperm.symm.subset (List.mem_cons_self ..))).elim (fun h ↦ h ▸ le_rfl)
        ((List.pairwise_cons.mp hp₁).1 b))
      ((List.mem_cons.mp (hperm.subset (List.mem_cons_self ..))).elim (fun h ↦ h ▸ le_rfl)
        ((List.pairwise_cons.mp hp₂).1 a))
    subst hab; congr 1
    exact generic_pairwise_perm_eq (List.pairwise_cons.mp hp₁).2
      (List.pairwise_cons.mp hp₂).2 ((List.perm_cons a).mp hperm)

private lemma generic_isCompl_basis_span_compl {ι M : Type*} [AddCommGroup M] [Module ℂ M]
    (b : Module.Basis ι ℂ M) (s : Set ι) :
    IsCompl (Submodule.span ℂ (b '' s)) (Submodule.span ℂ (b '' {i | i ∉ s})) := by
  classical
  have hcoeff : ∀ (t : Set ι) {y : M},
      y ∈ Submodule.span ℂ (b '' t) → ∀ i ∉ t, (b.repr y) i = 0 := by
    intro t y hy i hi
    induction hy using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨j, hj, rfl⟩; rw [b.repr_self, Finsupp.single_apply]
      split_ifs with hji
      · exact absurd (hji ▸ hj) hi
      · rfl
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => rw [map_add, Finsupp.add_apply, ih₁, ih₂, add_zero]
    | smul c _ _ ih => rw [map_smul, Finsupp.smul_apply, ih, smul_zero]
  rw [isCompl_iff]; refine ⟨?_, ?_⟩
  · rw [disjoint_iff, eq_bot_iff]; intro x hx
    obtain ⟨hx₁, hx₂⟩ := Submodule.mem_inf.mp hx; rw [Submodule.mem_bot]
    apply b.repr.injective; ext i; rw [map_zero, Finsupp.zero_apply]
    by_cases hi : i ∈ s
    · exact hcoeff {j | j ∉ s} hx₂ i (by simp [hi])
    · exact hcoeff s hx₁ i hi
  · rw [codisjoint_iff, eq_top_iff]; intro x _
    rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : i ∈ s
    · exact Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩))
    · exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩))

private noncomputable def generic_basisOfSubmoduleSpan {ι M : Type*} [AddCommGroup M] [Module ℂ M]
    (b : Module.Basis ι ℂ M) (s : Set ι) : Module.Basis s ℂ (Submodule.span ℂ (b '' s)) :=
  (Module.Basis.span
    (b.linearIndependent.comp (Subtype.val : s → ι) Subtype.val_injective)).map
    (LinearEquiv.ofEq _ _ (congrArg (Submodule.span ℂ) (Set.image_eq_range b s).symm))

private lemma coe_generic_basisOfSubmoduleSpan {ι M : Type*} [AddCommGroup M] [Module ℂ M]
    (b : Module.Basis ι ℂ M) (s : Set ι) (x : s) :
    (generic_basisOfSubmoduleSpan b s x : M) = b x.1 := by
  simp only [generic_basisOfSubmoduleSpan, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    Module.Basis.span_apply]; rfl

private lemma generic_foldr_bracket_mk {A : Type*} [LieRing A] [LieAlgebra ℂ A]
    (T : LieSubalgebra ℂ A) (xs : List T) (z : A) :
    xs.foldr (fun (x : T) (q : A ⧸ T.toLieSubmodule) ↦ ⁅x, q⁆)
        (Submodule.Quotient.mk z : A ⧸ T.toLieSubmodule) =
      Submodule.Quotient.mk (xs.foldr (fun (x : T) (t : A) ↦ ⁅(x : A), t⁆) z) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => rw [List.foldr_cons, List.foldr_cons, ih]; rfl

private lemma generic_semiDirect_whittakerPair
    {K : Type*} [LieRing K] [LieAlgebra ℂ K] (S : LieSubalgebra ℂ K) (D : LieDerivation ℂ K K)
    (hloc : IsLocallyNilpotentAction S (K ⧸ S.toLieSubmodule))
    (hD : ∀ x : S, D (x : K) ∈ S)
    (hS_ab : ∀ x y : S, ⁅x, y⁆ = 0) :
    IsWhittakerPair (K ⋊⁅D.lineHom⁆ ℂ) (S.map (LieAlgebra.SemiDirectSum.inl D.lineHom)) := by
  classical
  refine ⟨?_, ?_⟩
  · intro q
    obtain ⟨⟨z₁, c⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨n, hn⟩ := hloc (Submodule.Quotient.mk z₁)
    refine ⟨n + 1, fun xs hxs ↦ ?_⟩
    rcases List.eq_nil_or_concat xs with rfl | ⟨ys, x₀, rfl⟩
    · simp at hxs
    rw [List.concat_eq_append] at hxs ⊢
    let S' := S.map (LieAlgebra.SemiDirectSum.inl D.lineHom)
    have hu_mem : ∀ u : S',
        ∃ y : K, y ∈ S ∧ LieAlgebra.SemiDirectSum.inl D.lineHom y = (u : K ⋊⁅D.lineHom⁆ ℂ) :=
      fun u ↦ (LieSubalgebra.mem_map _ _ _).mp u.property
    let pick : S' → S := fun u ↦ ⟨(hu_mem u).choose, (hu_mem u).choose_spec.1⟩
    have hpick : ∀ u : S',
        (u : K ⋊⁅D.lineHom⁆ ℂ) = LieAlgebra.SemiDirectSum.inl D.lineHom (pick u : K) :=
      fun u ↦ (hu_mem u).choose_spec.2.symm
    have hfoldr_inl : ∀ (us : List S') (w₀ : K),
        us.foldr (fun (x : S') w ↦ ⁅(x : K ⋊⁅D.lineHom⁆ ℂ), w⁆)
            (LieAlgebra.SemiDirectSum.inl D.lineHom w₀) = LieAlgebra.SemiDirectSum.inl D.lineHom
            ((us.map pick).foldr (fun (x : S) w ↦ ⁅(x : K), w⁆) w₀) := by
      intro us w₀; induction us with
      | nil => rfl
      | cons u _ ih =>
        rw [List.foldr_cons, List.map_cons, List.foldr_cons, ih, hpick u, ← LieHom.map_lie]
    have hfoldr_sub : ∀ (us : List S) (w₁ w₂ : K),
        us.foldr (fun (x : S) w ↦ ⁅(x : K), w⁆) (w₁ - w₂) =
          us.foldr (fun (x : S) w ↦ ⁅(x : K), w⁆) w₁ -
            us.foldr (fun (x : S) w ↦ ⁅(x : K), w⁆) w₂ := fun us w₁ w₂ ↦ by
      induction us with | nil => rfl | cons _ _ ih => simp only [List.foldr_cons, ih, lie_sub]
    have hfoldr_smul : ∀ (us : List S) (r : ℂ) (w₀ : K),
        us.foldr (fun (x : S) w ↦ ⁅(x : K), w⁆) (r • w₀) =
          r • us.foldr (fun (x : S) w ↦ ⁅(x : K), w⁆) w₀ := fun us r w₀ ↦ by
      induction us with | nil => rfl | cons _ _ ih => simp only [List.foldr_cons, ih, lie_smul]
    have hfoldr_mem : ∀ (us : List S) {w₀ : K}, w₀ ∈ S →
        us.foldr (fun (x : S) w ↦ ⁅(x : K), w⁆) w₀ ∈ S := fun us w₀ hw₀ ↦ by
      induction us with | nil => exact hw₀ | cons u _ ih => exact S.lie_mem u.property ih
    have hstep1 : ⁅(x₀ : K ⋊⁅D.lineHom⁆ ℂ), (⟨z₁, c⟩ : K ⋊⁅D.lineHom⁆ ℂ)⁆ =
        LieAlgebra.SemiDirectSum.inl D.lineHom (⁅(pick x₀ : K), z₁⁆ - c • D (pick x₀ : K)) := by
      rw [hpick x₀, LieAlgebra.SemiDirectSum.inl_eq_mk, LieAlgebra.SemiDirectSum.lie_eq_mk]
      ext <;> simp [LieDerivation.lineHom_apply, Ring.lie_def]
    have hz₁_mem :
        (ys.map pick).foldr (fun (x : S) w ↦ ⁅(x : K), w⁆) ⁅(pick x₀ : K), z₁⁆ ∈ S := by
      refine (Submodule.Quotient.mk_eq_zero (S.toLieSubmodule : Submodule ℂ K)).mp ?_
      rw [show (ys.map pick).foldr (fun (x : S) w ↦ ⁅(x : K), w⁆) ⁅(pick x₀ : K), z₁⁆ =
            ((ys.map pick) ++ [pick x₀]).foldr (fun (x : S) w ↦ ⁅(x : K), w⁆) z₁ from by
          simp only [List.foldr_append, List.foldr_cons, List.foldr_nil],
        ← generic_foldr_bracket_mk S]
      exact isLocallyNilpotentAction_foldr_of_le hn (by simp at hxs ⊢; omega)
    have hD_mem : (ys.map pick).foldr (fun (x : S) w ↦ ⁅(x : K), w⁆) (D (pick x₀ : K)) ∈ S :=
      hfoldr_mem (ys.map pick) (hD (pick x₀))
    rw [generic_foldr_bracket_mk S' (ys ++ [x₀]) ⟨z₁, c⟩, Submodule.Quotient.mk_eq_zero,
      List.foldr_append, List.foldr_cons, List.foldr_nil, hstep1, hfoldr_inl,
      hfoldr_sub, hfoldr_smul]
    exact (LieSubalgebra.mem_map _ _ _).mpr
      ⟨_, S.toSubmodule.sub_mem hz₁_mem (S.toSubmodule.smul_mem c hD_mem), rfl⟩
  · rw [eq_bot_iff]; intro x hx; rw [LieSubmodule.mem_iInf] at hx; have hx1 := hx 1
    rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero] at hx1
    have htriv : ⁅(⊤ : LieIdeal ℂ (S.map (LieAlgebra.SemiDirectSum.inl D.lineHom))),
        (⊤ : LieIdeal ℂ (S.map (LieAlgebra.SemiDirectSum.inl D.lineHom)))⁆ = ⊥ := by
      rw [eq_bot_iff, ← LieSubmodule.toSubmodule_le_toSubmodule,
        LieSubmodule.lieIdeal_oper_eq_linear_span, Submodule.span_le]
      rintro _ ⟨⟨⟨_, ⟨u, hu, rfl⟩⟩, -⟩, ⟨⟨_, ⟨v, hv, rfl⟩⟩, -⟩, rfl⟩
      apply Subtype.ext
      change ⁅LieAlgebra.SemiDirectSum.inl D.lineHom u,
        LieAlgebra.SemiDirectSum.inl D.lineHom v⁆ = 0
      rw [← LieHom.map_lie,
        show ⁅u, v⁆ = 0 from congrArg Subtype.val (hS_ab ⟨u, hu⟩ ⟨v, hv⟩), map_zero]
    rwa [htriv] at hx1

private lemma generic_map_incl_smul_whittakerGen
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] (a : LieSubalgebra ℂ L) (ψ : WhittakerFunction a)
    (v : UniversalWhittakerModule a ψ) (hv : v ∈ whittakerSpace a ψ (UniversalWhittakerModule a ψ))
    (ua : UniversalEnvelopingAlgebra ℂ a) :
    TauCeti.UniversalEnvelopingAlgebra.map ℂ a.incl ua • v = ψ.toAlgebraHom ua • v := by
  induction ua using induction_ι with
  | algebraMap r => rw [AlgHom.commutes, AlgHom.commutes, algebraMap_smul, algebraMap_smul]
  | ι x =>
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι, ψ.toAlgebraHom_ι]
    simpa [TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket] using hv x
  | add u₁ u₂ ih₁ ih₂ => rw [map_add, map_add, add_smul, add_smul, ih₁, ih₂]
  | mul u₁ u₂ ih₁ ih₂ =>
    rw [map_mul, map_mul, mul_smul, ih₂, smul_comm, ih₁, ← mul_smul, mul_comm (ψ.toAlgebraHom u₁)]

private lemma generic_bracket_iota_smul_eq_sub
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] (a : LieSubalgebra ℂ L) (ψ : WhittakerFunction a)
    (x : a) (z : L) (α β : ℂ) (w : a)
    (hlie : ⁅(x : L), z⁆ = (-β) • (w : L)) (hx : ψ.apply x = α) :
    ⁅(x : L), UniversalEnvelopingAlgebra.ι ℂ z • whittakerGen a ψ⁆ =
      α • (UniversalEnvelopingAlgebra.ι ℂ z • whittakerGen a ψ) -
        (β * ψ.apply w) • whittakerGen a ψ := by
  rw [TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket, ← mul_smul]
  have hcomm : UniversalEnvelopingAlgebra.ι ℂ (x : L) * UniversalEnvelopingAlgebra.ι ℂ z =
      UniversalEnvelopingAlgebra.ι ℂ z * UniversalEnvelopingAlgebra.ι ℂ (x : L) +
        UniversalEnvelopingAlgebra.ι ℂ ⁅(x : L), z⁆ := by
    rw [LieHom.map_lie, LieRing.of_associative_ring_bracket]; abel
  have hact : ∀ y : a, UniversalEnvelopingAlgebra.ι ℂ (y : L) • whittakerGen a ψ =
      ψ.apply y • whittakerGen a ψ := fun y ↦ by
    simpa [TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket] using
      whittakerGen_mem_whittakerSpace a ψ y
  rw [hcomm, add_smul, mul_smul, hact x, hx, smul_comm, hlie, map_smul, smul_assoc, hact w,
    smul_smul, neg_mul, neg_smul, ← sub_eq_add_neg]

private lemma generic_whittaker_step_sub {L V : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
    {x : L} {v₁ v₂ w : V} {α β₁ β₂ c : ℂ}
    (h₁ : ⁅x, v₁⁆ = α • v₁ - β₁ • w) (h₂ : ⁅x, v₂⁆ = α • v₂ - β₂ • w)
    (hcoeff : (2 : ℂ) * β₁ = c * β₂) :
    ⁅x, (2 : ℂ) • v₁ - c • v₂⁆ = α • ((2 : ℂ) • v₁ - c • v₂) := by
  rw [lie_sub, lie_smul, lie_smul, h₁, h₂]
  simp only [smul_sub, smul_comm _ α, smul_smul, hcoeff, mul_comm α 2]; abel

private lemma generic_whittaker_hzero
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] (a : LieSubalgebra ℂ L) (ψ : WhittakerFunction a)
    (u : UniversalWhittakerModule a ψ) :
    ⁅((0 : a) : L), u⁆ = ψ.apply 0 • u := by
  simp only [ZeroMemClass.coe_zero, zero_lie, WhittakerFunction.apply_zero, zero_smul]

private lemma generic_whittaker_hadd
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] (a : LieSubalgebra ℂ L) (ψ : WhittakerFunction a)
    {u : UniversalWhittakerModule a ψ} {y₁ y₂ : a}
    (ih₁ : ⁅(y₁ : L), u⁆ = ψ.apply y₁ • u) (ih₂ : ⁅(y₂ : L), u⁆ = ψ.apply y₂ • u) :
    ⁅((y₁ + y₂ : a) : L), u⁆ = ψ.apply (y₁ + y₂) • u := by
  rw [AddMemClass.coe_add, add_lie, ih₁, ih₂, WhittakerFunction.apply_add, add_smul]

private lemma generic_whittaker_hsmul
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] (a : LieSubalgebra ℂ L) (ψ : WhittakerFunction a)
    {u : UniversalWhittakerModule a ψ} (r : ℂ) {y : a}
    (ih : ⁅(y : L), u⁆ = ψ.apply y • u) :
    ⁅((r • y : a) : L), u⁆ = ψ.apply (r • y) • u := by
  rw [SetLike.val_smul, smul_lie, ih, WhittakerFunction.apply_smul, smul_smul]

end GenericHelpers

/-! ### 2. Degree Derivation on $\mathfrak{sl}_2 \otimes \mathbb{C}[t, t^{-1}]$ and
$\widehat{\mathfrak{sl}_2}$ -/

section DegreeDerivation

private lemma loopAlgebra_linear_ext {M : Type*} [AddCommGroup M] [Module ℂ M]
    (F : LieAlgebra.loopAlgebra ℂ ℤ Sl2 →ₗ[ℂ] M)
    (h : ∀ (k : ℤ) (x : Sl2), F (AddMonoidAlgebra.single k 1 ⊗ₜ[ℂ] x) = 0)
    (a : LieAlgebra.loopAlgebra ℂ ℤ Sl2) : F a = 0 := by
  induction a using TensorProduct.inductionOn with
  | tmul p x =>
    let b := AddMonoidAlgebra.basis ℤ ℂ
    have hp : p = ∑ k ∈ (b.repr p).support, b.repr p k • AddMonoidAlgebra.single k (1 : ℂ) := by
      conv_lhs => rw [← b.linearCombination_repr p, Finsupp.linearCombination_apply, Finsupp.sum]
      exact Finset.sum_congr rfl fun k _ ↦ rfl
    conv_lhs => rw [hp, TensorProduct.sum_tmul, map_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [← TensorProduct.smul_tmul', map_smul, h k x, smul_zero]
  | add u v hu hv => rw [map_add, hu, hv, add_zero]

private lemma loopAlgebra_bilinear_ext {M : Type*} [AddCommGroup M] [Module ℂ M]
    (B : LieAlgebra.loopAlgebra ℂ ℤ Sl2 →ₗ[ℂ] LieAlgebra.loopAlgebra ℂ ℤ Sl2 →ₗ[ℂ] M)
    (h : ∀ (k l : ℤ) (x y : Sl2),
      B (AddMonoidAlgebra.single k 1 ⊗ₜ[ℂ] x) (AddMonoidAlgebra.single l 1 ⊗ₜ[ℂ] y) = 0)
    (a b : LieAlgebra.loopAlgebra ℂ ℤ Sl2) : B a b = 0 :=
  loopAlgebra_linear_ext (B.flip b)
    (fun k x ↦ loopAlgebra_linear_ext (B (AddMonoidAlgebra.single k 1 ⊗ₜ[ℂ] x))
      (fun l y ↦ h k l x y) b) a

private noncomputable def loopPolyDegMap : AddMonoidAlgebra ℂ ℤ →ₗ[ℂ] AddMonoidAlgebra ℂ ℤ :=
  (AddMonoidAlgebra.basis ℤ ℂ).constr ℂ fun k : ℤ ↦
    (k : ℂ) • AddMonoidAlgebra.single k (1 : ℂ)

private noncomputable def loopSl2DegLinear :
    LieAlgebra.loopAlgebra ℂ ℤ Sl2 →ₗ[ℂ] LieAlgebra.loopAlgebra ℂ ℤ Sl2 :=
  LinearMap.rTensor Sl2 loopPolyDegMap

private lemma loopSl2DegLinear_tmul (k : ℤ) (x : Sl2) :
    loopSl2DegLinear (AddMonoidAlgebra.single k 1 ⊗ₜ[ℂ] x) =
      (k : ℂ) • (AddMonoidAlgebra.single k 1 ⊗ₜ[ℂ] x) := by
  have h1 : loopPolyDegMap (AddMonoidAlgebra.single k (1 : ℂ)) =
      (k : ℂ) • AddMonoidAlgebra.single k (1 : ℂ) := by
    change loopPolyDegMap (AddMonoidAlgebra.basis ℤ ℂ k) = _
    rw [loopPolyDegMap, Module.Basis.constr_basis]
  rw [loopSl2DegLinear, LinearMap.rTensor_tmul, h1, TensorProduct.smul_tmul']

private lemma loopSl2DegLinear_leibniz (a b : LieAlgebra.loopAlgebra ℂ ℤ Sl2) :
    loopSl2DegLinear ⁅a, b⁆ = ⁅a, loopSl2DegLinear b⁆ - ⁅b, loopSl2DegLinear a⁆ := by
  let L := LieAlgebra.loopAlgebra ℂ ℤ Sl2
  let d := loopSl2DegLinear
  let B : L →ₗ[ℂ] L →ₗ[ℂ] L :=
    { toFun := fun u ↦
        { toFun := fun v ↦ d ⁅u, v⁆ - (⁅u, d v⁆ - ⁅v, d u⁆)
          map_add' := fun v₁ v₂ ↦ by
            rw [lie_add u v₁ v₂, map_add, map_add, lie_add u (d v₁) (d v₂), add_lie v₁ v₂ (d u)]
            abel
          map_smul' := fun c v ↦ by
            rw [lie_smul c u v, map_smul, map_smul, lie_smul c u (d v), smul_lie c v (d u)]
            simp only [RingHom.id_apply, smul_sub] }
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [add_lie u₁ u₂ v, map_add, map_add, add_lie u₁ u₂ (d v), lie_add v (d u₁) (d u₂)]
        abel
      map_smul' := fun c u ↦ LinearMap.ext fun v ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply]
        rw [smul_lie c u v, map_smul, map_smul, smul_lie c u (d v), lie_smul c v (d u)]
        simp only [RingHom.id_apply, smul_sub] }
  have hB : B a b = 0 := loopAlgebra_bilinear_ext B (fun k l x y ↦ by
    change d ⁅AddMonoidAlgebra.single k 1 ⊗ₜ[ℂ] x, AddMonoidAlgebra.single l 1 ⊗ₜ[ℂ] y⁆ -
        (⁅AddMonoidAlgebra.single k 1 ⊗ₜ[ℂ] x, d (AddMonoidAlgebra.single l 1 ⊗ₜ[ℂ] y)⁆ -
          ⁅AddMonoidAlgebra.single l 1 ⊗ₜ[ℂ] y, d (AddMonoidAlgebra.single k 1 ⊗ₜ[ℂ] x)⁆) = 0
    simp only [d, loopSl2DegLinear_tmul]
    rw [lie_smul (l : ℂ) (AddMonoidAlgebra.single k (1 : ℂ) ⊗ₜ[ℂ] x)
        (AddMonoidAlgebra.single l (1 : ℂ) ⊗ₜ[ℂ] y),
      lie_smul (k : ℂ) (AddMonoidAlgebra.single l (1 : ℂ) ⊗ₜ[ℂ] y)
        (AddMonoidAlgebra.single k (1 : ℂ) ⊗ₜ[ℂ] x)]
    simp only [LieAlgebra.ExtendScalars.bracket_tmul, AddMonoidAlgebra.single_mul_single,
      one_mul, loopSl2DegLinear_tmul]
    rw [← lie_skew x y, TensorProduct.tmul_neg, smul_neg, smul_neg, add_comm l k,
      Int.cast_add, add_smul]; abel) a b
  exact sub_eq_zero.mp hB

/-- The degree derivation $\mathbf{d}(x \otimes t^k) = k (x \otimes t^k)$ on the loop algebra
$\mathfrak{sl}_2 \otimes \mathbb{C}[t, t^{-1}]$. -/
noncomputable def loopSl2DegDeriv :
    LieDerivation ℂ (LieAlgebra.loopAlgebra ℂ ℤ Sl2) (LieAlgebra.loopAlgebra ℂ ℤ Sl2) where
  toLinearMap := loopSl2DegLinear
  leibniz' := loopSl2DegLinear_leibniz

theorem loopSl2DegDeriv_tmul (k : ℤ) (x : Sl2) :
    loopSl2DegDeriv (AddMonoidAlgebra.single k 1 ⊗ₜ[ℂ] x) =
      (k : ℂ) • (AddMonoidAlgebra.single k 1 ⊗ₜ[ℂ] x) := loopSl2DegLinear_tmul k x

@[simp] theorem loopSl2DegDeriv_T_tmul (k : ℤ) (x : Sl2) :
    loopSl2DegDeriv (LaurentPolynomial.T k ⊗ₜ[ℂ] x) =
      (k : ℂ) • (LaurentPolynomial.T k ⊗ₜ[ℂ] x) := by
  simpa using loopSl2DegDeriv_tmul k x

/-- Skewness of the affine 2-cocycle under the degree derivation `loopSl2DegDeriv`:
$c(\mathbf{d} x, y) + c(x, \mathbf{d} y) = 0$. -/
theorem affineSl2Cocycle_degDeriv_skew (Φ : LinearMap.BilinForm ℂ Sl2)
    (hΦ : Φ.lieInvariant Sl2) (hΦs : Φ.IsSymm)
    (x y : LieAlgebra.loopAlgebra ℂ ℤ Sl2) :
    (AffineSl2Cocycle Φ hΦ hΦs :
        LieModule.Cohomology.twoCochain ℂ (LieAlgebra.loopAlgebra ℂ ℤ Sl2)
          (_root_.TrivialLieModule ℂ (LieAlgebra.loopAlgebra ℂ ℤ Sl2) ℂ))
        (loopSl2DegDeriv x) y +
      (AffineSl2Cocycle Φ hΦ hΦs :
          LieModule.Cohomology.twoCochain ℂ (LieAlgebra.loopAlgebra ℂ ℤ Sl2)
            (_root_.TrivialLieModule ℂ (LieAlgebra.loopAlgebra ℂ ℤ Sl2) ℂ))
        x (loopSl2DegDeriv y) = 0 := by
  apply (_root_.TrivialLieModule.equiv ℂ (LieAlgebra.loopAlgebra ℂ ℤ Sl2) ℂ).injective
  rw [map_add, map_zero, LieAlgebra.LoopAlgebra.twoCocycleOfBilinear_coe,
    LieAlgebra.LoopAlgebra.twoCochainOfBilinear_apply_apply,
    LieAlgebra.LoopAlgebra.twoCochainOfBilinear_apply_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  let P := LieAlgebra.LoopAlgebra.residuePairing ℂ ℤ Sl2 Φ
  let L := LieAlgebra.loopAlgebra ℂ ℤ Sl2
  let B : L →ₗ[ℂ] L →ₗ[ℂ] ℂ :=
    { toFun := fun u ↦
        { toFun := fun v ↦ P (loopSl2DegDeriv u) v + P u (loopSl2DegDeriv v)
          map_add' := fun v₁ v₂ ↦ by simp only [map_add]; ring
          map_smul' := fun r v ↦ by simp only [map_smul, RingHom.id_apply, smul_eq_mul]; ring }
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]; ring
      map_smul' := fun r u ↦ LinearMap.ext fun v ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
          RingHom.id_apply, smul_eq_mul]; ring }
  exact loopAlgebra_bilinear_ext B (fun k l u v ↦ by
    change P (loopSl2DegDeriv (AddMonoidAlgebra.single k 1 ⊗ₜ[ℂ] u))
        (AddMonoidAlgebra.single l 1 ⊗ₜ[ℂ] v) +
      P (AddMonoidAlgebra.single k 1 ⊗ₜ[ℂ] u)
        (loopSl2DegDeriv (AddMonoidAlgebra.single l 1 ⊗ₜ[ℂ] v)) = 0
    rw [loopSl2DegDeriv_tmul, loopSl2DegDeriv_tmul, map_smul, LinearMap.smul_apply, map_smul,
      smul_eq_mul, smul_eq_mul, ← add_mul]
    by_cases hkl : k + l = 0
    · have h0 : (k : ℂ) + (l : ℂ) = 0 := by exact_mod_cast hkl
      rw [h0, zero_mul]
    · have hne : k ≠ -l := by omega
      have hres : P (AddMonoidAlgebra.single k (1 : ℂ) ⊗ₜ[ℂ] u)
          (AddMonoidAlgebra.single l (1 : ℂ) ⊗ₜ[ℂ] v) = 0 := by
        rw [LieAlgebra.LoopAlgebra.residuePairing_apply_apply,
          LieAlgebra.LoopAlgebra.toFinsupp_single_tmul,
          LieAlgebra.LoopAlgebra.toFinsupp_single_tmul]; simp [hne]
      rw [hres, mul_zero]) x y

/-- The lifted degree derivation $\mathbf{d}$ on $\widehat{\mathfrak{sl}_2}$ acting by
$x \otimes t^k \mapsto k (x \otimes t^k)$ and $\mathbf{k} \mapsto 0$. -/
@[expose] noncomputable def affineSl2DegDeriv (Φ : LinearMap.BilinForm ℂ Sl2)
    (hΦ : Φ.lieInvariant Sl2) (hΦs : Φ.IsSymm) :
    LieDerivation ℂ (AffineSl2 Φ hΦ hΦs) (AffineSl2 Φ hΦ hΦs) :=
  LieAlgebra.ofTwoCocycle.derivation (AffineSl2Cocycle Φ hΦ hΦs) loopSl2DegDeriv
    (affineSl2Cocycle_degDeriv_skew Φ hΦ hΦs)

theorem affineSl2DegDeriv_def (Φ : LinearMap.BilinForm ℂ Sl2)
    (hΦ : Φ.lieInvariant Sl2) (hΦs : Φ.IsSymm) :
    affineSl2DegDeriv Φ hΦ hΦs = LieAlgebra.ofTwoCocycle.derivation (AffineSl2Cocycle Φ hΦ hΦs)
      loopSl2DegDeriv (affineSl2Cocycle_degDeriv_skew Φ hΦ hΦs) := rfl

theorem affineSl2DegDeriv_affineSl2Loop (Φ : LinearMap.BilinForm ℂ Sl2)
    (hΦ : Φ.lieInvariant Sl2) (hΦs : Φ.IsSymm) (x : Sl2) (k : ℤ) :
    affineSl2DegDeriv Φ hΦ hΦs (affineSl2Loop Φ hΦ hΦs x k) =
      (k : ℂ) • affineSl2Loop Φ hΦ hΦs x k := by
  change affineSl2DegDeriv Φ hΦ hΦs (LieAlgebra.ofProd (AffineSl2Cocycle Φ hΦ hΦs)
      (AddMonoidAlgebra.single k 1 ⊗ₜ[ℂ] x, 0)) =
    (k : ℂ) • LieAlgebra.ofProd (AffineSl2Cocycle Φ hΦ hΦs)
      (AddMonoidAlgebra.single k 1 ⊗ₜ[ℂ] x, 0)
  rw [affineSl2DegDeriv_def, LieAlgebra.ofTwoCocycle.derivation_ofProd, loopSl2DegDeriv_tmul]
  apply (LieAlgebra.ofProd (AffineSl2Cocycle Φ hΦ hΦs)).symm.injective; simp [← LieAlgebra.of_smul]

@[simp] theorem affineSl2DegDeriv_eLoop (Φ : LinearMap.BilinForm ℂ Sl2)
    (hΦ : Φ.lieInvariant Sl2) (hΦs : Φ.IsSymm) (k : ℤ) :
    affineSl2DegDeriv Φ hΦ hΦs (eLoop Φ hΦ hΦs k) = (k : ℂ) • eLoop Φ hΦ hΦs k :=
  affineSl2DegDeriv_affineSl2Loop Φ hΦ hΦs sl2E k

@[simp] theorem affineSl2DegDeriv_hLoop (Φ : LinearMap.BilinForm ℂ Sl2)
    (hΦ : Φ.lieInvariant Sl2) (hΦs : Φ.IsSymm) (k : ℤ) :
    affineSl2DegDeriv Φ hΦ hΦs (hLoop Φ hΦ hΦs k) = (k : ℂ) • hLoop Φ hΦ hΦs k :=
  affineSl2DegDeriv_affineSl2Loop Φ hΦ hΦs sl2H k

@[simp] theorem affineSl2DegDeriv_fLoop (Φ : LinearMap.BilinForm ℂ Sl2)
    (hΦ : Φ.lieInvariant Sl2) (hΦs : Φ.IsSymm) (k : ℤ) :
    affineSl2DegDeriv Φ hΦ hΦs (fLoop Φ hΦ hΦs k) = (k : ℂ) • fLoop Φ hΦ hΦs k :=
  affineSl2DegDeriv_affineSl2Loop Φ hΦ hΦs sl2F k

@[simp] theorem affineSl2DegDeriv_kCenter (Φ : LinearMap.BilinForm ℂ Sl2)
    (hΦ : Φ.lieInvariant Sl2) (hΦs : Φ.IsSymm) :
    affineSl2DegDeriv Φ hΦ hΦs (kCenter Φ hΦ hΦs) = 0 := by
  apply (LieAlgebra.ofProd (AffineSl2Cocycle Φ hΦ hΦs)).symm.injective
  change (LieAlgebra.ofProd (AffineSl2Cocycle Φ hΦ hΦs)).symm
      (affineSl2DegDeriv Φ hΦ hΦs
        (LieAlgebra.ofTwoCocycle.centralElement (AffineSl2Cocycle Φ hΦ hΦs))) = _
  rw [affineSl2DegDeriv_def, LieAlgebra.ofTwoCocycle.ofProd_symm_derivation,
    LieAlgebra.ofTwoCocycle.ofProd_symm_centralElement]
  simp [LieAlgebra.of_symm_zero]

end DegreeDerivation

/-! ### 3. The Affine Kac--Moody Algebra $\widetilde{\mathfrak{sl}_2}$ and its PBW Basis -/

/-- The affine Kac--Moody Lie algebra
$\widetilde{\mathfrak{sl}_2} = \widehat{\mathfrak{sl}_2} \oplus \mathbb{C}\mathbf{d}$
obtained by adjoining the degree derivation $\mathbf{d}$ to $\widehat{\mathfrak{sl}_2}$. -/
abbrev AffineSl2Ext (Φ : LinearMap.BilinForm ℂ Sl2)
    (hΦ : Φ.lieInvariant Sl2) (hΦs : Φ.IsSymm) :=
  AffineSl2 Φ hΦ hΦs ⋊⁅(affineSl2DegDeriv Φ hΦ hΦs).lineHom⁆ ℂ

section AffineSl2ExtSetup

variable (Φ : LinearMap.BilinForm ℂ Sl2) (hΦ : Φ.lieInvariant Sl2) (hΦs : Φ.IsSymm)

/-- The canonical Lie algebra embedding $\widehat{\mathfrak{sl}_2} \hookrightarrow
\widetilde{\mathfrak{sl}_2}$. -/
@[expose] noncomputable def inlExt : AffineSl2 Φ hΦ hΦs →ₗ⁅ℂ⁆ AffineSl2Ext Φ hΦ hΦs :=
  LieAlgebra.SemiDirectSum.inl _

theorem inlExt_def : inlExt Φ hΦ hΦs = LieAlgebra.SemiDirectSum.inl _ := rfl
@[simp] theorem inlExt_apply (z : AffineSl2 Φ hΦ hΦs) :
    inlExt Φ hΦ hΦs z = LieAlgebra.SemiDirectSum.inl _ z := rfl

/-- The degree derivation generator $\mathbf{d} = (0, 1) \in \widetilde{\mathfrak{sl}_2}$. -/
@[expose] noncomputable def dDerivGen : AffineSl2Ext Φ hΦ hΦs :=
  LieAlgebra.SemiDirectSum.inr _ (1 : ℂ)

theorem dDerivGen_def : dDerivGen Φ hΦ hΦs = LieAlgebra.SemiDirectSum.inr _ (1 : ℂ) := rfl

/-- The loop element $x \otimes t^k \in \widetilde{\mathfrak{sl}_2}$. -/
@[expose] noncomputable def xLoopExt (x : Sl2) (k : ℤ) : AffineSl2Ext Φ hΦ hΦs :=
  inlExt Φ hΦ hΦs (affineSl2Loop Φ hΦ hΦs x k)

/-- The basis element $\mathrm{e} \otimes t^k \in \widetilde{\mathfrak{sl}_2}$. -/
@[expose] noncomputable def eLoopExt (k : ℤ) : AffineSl2Ext Φ hΦ hΦs := xLoopExt Φ hΦ hΦs sl2E k
/-- The basis element $\mathrm{h} \otimes t^k \in \widetilde{\mathfrak{sl}_2}$. -/
@[expose] noncomputable def hLoopExt (k : ℤ) : AffineSl2Ext Φ hΦ hΦs := xLoopExt Φ hΦ hΦs sl2H k
/-- The basis element $\mathrm{f} \otimes t^k \in \widetilde{\mathfrak{sl}_2}$. -/
@[expose] noncomputable def fLoopExt (k : ℤ) : AffineSl2Ext Φ hΦ hΦs := xLoopExt Φ hΦ hΦs sl2F k
/-- The central element $\mathbf{k} \in \widetilde{\mathfrak{sl}_2}$. -/
@[expose] noncomputable def kCenterExt : AffineSl2Ext Φ hΦ hΦs :=
  inlExt Φ hΦ hΦs (kCenter Φ hΦ hΦs)

theorem xLoopExt_def (x : Sl2) (k : ℤ) :
    xLoopExt Φ hΦ hΦs x k = inlExt Φ hΦ hΦs (affineSl2Loop Φ hΦ hΦs x k) := rfl
theorem eLoopExt_def (k : ℤ) : eLoopExt Φ hΦ hΦs k = inlExt Φ hΦ hΦs (eLoop Φ hΦ hΦs k) := rfl
theorem hLoopExt_def (k : ℤ) : hLoopExt Φ hΦ hΦs k = inlExt Φ hΦ hΦs (hLoop Φ hΦ hΦs k) := rfl
theorem fLoopExt_def (k : ℤ) : fLoopExt Φ hΦ hΦs k = inlExt Φ hΦ hΦs (fLoop Φ hΦ hΦs k) := rfl
theorem kCenterExt_def : kCenterExt Φ hΦ hΦs = inlExt Φ hΦ hΦs (kCenter Φ hΦ hΦs) := rfl

theorem lie_dDerivGen_xLoopExt (x : Sl2) (k : ℤ) :
    ⁅dDerivGen Φ hΦ hΦs, xLoopExt Φ hΦ hΦs x k⁆ = (k : ℂ) • xLoopExt Φ hΦ hΦs x k := by
  rw [dDerivGen_def, xLoopExt_def, inlExt_apply,
    LieDerivation.lie_inr_lineHom_one_inl, affineSl2DegDeriv_affineSl2Loop, map_smul]

theorem lie_xLoopExt_dDerivGen (x : Sl2) (k : ℤ) :
    ⁅xLoopExt Φ hΦ hΦs x k, dDerivGen Φ hΦ hΦs⁆ = (-k : ℂ) • xLoopExt Φ hΦ hΦs x k := by
  rw [← lie_skew, lie_dDerivGen_xLoopExt, ← neg_smul, ← Int.cast_neg]

theorem lie_dDerivGen_eLoopExt (k : ℤ) :
    ⁅dDerivGen Φ hΦ hΦs, eLoopExt Φ hΦ hΦs k⁆ = (k : ℂ) • eLoopExt Φ hΦ hΦs k :=
  lie_dDerivGen_xLoopExt Φ hΦ hΦs sl2E k
theorem lie_eLoopExt_dDerivGen (k : ℤ) :
    ⁅eLoopExt Φ hΦ hΦs k, dDerivGen Φ hΦ hΦs⁆ = (-k : ℂ) • eLoopExt Φ hΦ hΦs k :=
  lie_xLoopExt_dDerivGen Φ hΦ hΦs sl2E k
theorem lie_dDerivGen_hLoopExt (k : ℤ) :
    ⁅dDerivGen Φ hΦ hΦs, hLoopExt Φ hΦ hΦs k⁆ = (k : ℂ) • hLoopExt Φ hΦ hΦs k :=
  lie_dDerivGen_xLoopExt Φ hΦ hΦs sl2H k
theorem lie_hLoopExt_dDerivGen (k : ℤ) :
    ⁅hLoopExt Φ hΦ hΦs k, dDerivGen Φ hΦ hΦs⁆ = (-k : ℂ) • hLoopExt Φ hΦ hΦs k :=
  lie_xLoopExt_dDerivGen Φ hΦ hΦs sl2H k
theorem lie_dDerivGen_fLoopExt (k : ℤ) :
    ⁅dDerivGen Φ hΦ hΦs, fLoopExt Φ hΦ hΦs k⁆ = (k : ℂ) • fLoopExt Φ hΦ hΦs k :=
  lie_dDerivGen_xLoopExt Φ hΦ hΦs sl2F k
theorem lie_fLoopExt_dDerivGen (k : ℤ) :
    ⁅fLoopExt Φ hΦ hΦs k, dDerivGen Φ hΦ hΦs⁆ = (-k : ℂ) • fLoopExt Φ hΦ hΦs k :=
  lie_xLoopExt_dDerivGen Φ hΦ hΦs sl2F k

theorem lie_kCenterExt_right (z : AffineSl2Ext Φ hΦ hΦs) :
    ⁅z, kCenterExt Φ hΦ hΦs⁆ = 0 := by
  rcases z with ⟨z₁, c⟩
  rw [kCenterExt_def, inlExt_apply, LieAlgebra.SemiDirectSum.inl_eq_mk,
    LieAlgebra.SemiDirectSum.lie_eq_mk]; ext <;> simp [Ring.lie_def]

theorem lie_kCenterExt_left (z : AffineSl2Ext Φ hΦ hΦs) :
    ⁅kCenterExt Φ hΦ hΦs, z⁆ = 0 := by
  rw [← lie_skew, lie_kCenterExt_right, neg_zero]

theorem lie_dDerivGen_kCenterExt :
    ⁅dDerivGen Φ hΦ hΦs, kCenterExt Φ hΦ hΦs⁆ = 0 :=
  lie_kCenterExt_right Φ hΦ hΦs (dDerivGen Φ hΦ hΦs)

theorem lie_eLoopExt_hLoopExt (k l : ℤ) :
    ⁅eLoopExt Φ hΦ hΦs k, hLoopExt Φ hΦ hΦs l⁆ = (-2 : ℂ) • eLoopExt Φ hΦ hΦs (k + l) := by
  rw [eLoopExt_def, hLoopExt_def, ← LieHom.map_lie, lie_eLoop_hLoop, map_smul]; rfl

theorem lie_hLoopExt_eLoopExt (k l : ℤ) :
    ⁅hLoopExt Φ hΦ hΦs k, eLoopExt Φ hΦ hΦs l⁆ = (2 : ℂ) • eLoopExt Φ hΦ hΦs (k + l) := by
  rw [← lie_skew, lie_eLoopExt_hLoopExt, add_comm l k, neg_smul, neg_neg]

theorem lie_eLoopExt_eLoopExt (k l : ℤ) :
    ⁅eLoopExt Φ hΦ hΦs k, eLoopExt Φ hΦ hΦs l⁆ = 0 := by
  rw [eLoopExt_def, eLoopExt_def, ← LieHom.map_lie, lie_eLoop_eLoop, map_zero]

private noncomputable def affineSl2ExtBasis :
    Module.Basis (AffineSl2Idx ⊕ Unit) ℂ (AffineSl2Ext Φ hΦ hΦs) :=
  ((affineSl2Basis Φ hΦ hΦs).prod (Module.Basis.singleton Unit ℂ)).map
    (LieAlgebra.SemiDirectSum.toProdl _).symm

private lemma affineSl2ExtBasis_inl_eIdx (k : ℤ) :
    affineSl2ExtBasis Φ hΦ hΦs (Sum.inl (.eIdx k)) = eLoopExt Φ hΦ hΦs k := by
  simp [affineSl2ExtBasis, eLoopExt_def]
private lemma affineSl2ExtBasis_inl_fIdx (k : ℤ) :
    affineSl2ExtBasis Φ hΦ hΦs (Sum.inl (.fIdx k)) = fLoopExt Φ hΦ hΦs k := by
  simp [affineSl2ExtBasis, fLoopExt_def]
private lemma affineSl2ExtBasis_inl_hIdx (k : ℤ) :
    affineSl2ExtBasis Φ hΦ hΦs (Sum.inl (.hIdx k)) = hLoopExt Φ hΦ hΦs k := by
  simp [affineSl2ExtBasis, hLoopExt_def]
private lemma affineSl2ExtBasis_inl_kIdx :
    affineSl2ExtBasis Φ hΦ hΦs (Sum.inl .kIdx) = kCenterExt Φ hΦ hΦs := by
  simp [affineSl2ExtBasis, kCenterExt_def]
private lemma affineSl2ExtBasis_inr :
    affineSl2ExtBasis Φ hΦ hΦs (Sum.inr ()) = dDerivGen Φ hΦ hΦs := by
  simp [affineSl2ExtBasis, dDerivGen_def]

/-- The abelian Lie subalgebra
$\mathfrak{a} = \mathrm{e} \otimes \mathbb{C}[t, t^{-1}] \oplus \mathbb{C}\mathbf{k} \subseteq
\widetilde{\mathfrak{sl}_2}$. -/
@[expose] noncomputable def affineSl2ExtSubalg : LieSubalgebra ℂ (AffineSl2Ext Φ hΦ hΦs) :=
  (affineSl2Subalg Φ hΦ hΦs).map (inlExt Φ hΦ hΦs)

theorem affineSl2ExtSubalg_def :
    affineSl2ExtSubalg Φ hΦ hΦs = (affineSl2Subalg Φ hΦ hΦs).map (inlExt Φ hΦ hΦs) := rfl

theorem kCenterExt_mem_affineSl2ExtSubalg :
    kCenterExt Φ hΦ hΦs ∈ affineSl2ExtSubalg Φ hΦ hΦs :=
  ⟨kCenter Φ hΦ hΦs, kCenter_mem_affineSl2Subalg Φ hΦ hΦs, rfl⟩

theorem eLoopExt_mem_affineSl2ExtSubalg (k : ℤ) :
    eLoopExt Φ hΦ hΦs k ∈ affineSl2ExtSubalg Φ hΦ hΦs :=
  ⟨eLoop Φ hΦ hΦs k, eLoop_mem_affineSl2Subalg Φ hΦ hΦs k, rfl⟩

theorem lie_affineSl2ExtSubalg_eq_zero (x y : affineSl2ExtSubalg Φ hΦ hΦs) : ⁅x, y⁆ = 0 := by
  rcases x with ⟨_, ⟨x₁, hx₁, rfl⟩⟩; rcases y with ⟨_, ⟨y₁, hy₁, rfl⟩⟩
  apply Subtype.ext; change ⁅inlExt Φ hΦ hΦs x₁, inlExt Φ hΦ hΦs y₁⁆ = 0
  have h0 : ⁅x₁, y₁⁆ = 0 :=
    congrArg Subtype.val (lie_affineSl2Subalg_eq_zero Φ hΦ hΦs ⟨x₁, hx₁⟩ ⟨y₁, hy₁⟩)
  rw [← LieHom.map_lie, h0, map_zero]

private lemma affineSl2DegDeriv_mem_affineSl2Subalg (x : affineSl2Subalg Φ hΦ hΦs) :
    affineSl2DegDeriv Φ hΦ hΦs (x : AffineSl2 Φ hΦ hΦs) ∈ affineSl2Subalg Φ hΦ hΦs := by
  have hx : (x : AffineSl2 Φ hΦ hΦs) = ∑ o ∈ ((affineSl2SubalgBasis Φ hΦ hΦs).repr x).support,
      ((affineSl2SubalgBasis Φ hΦ hΦs).repr x o) •
        (affineSl2SubalgBasis Φ hΦ hΦs o : AffineSl2 Φ hΦ hΦs) := by
    have h1 := (affineSl2SubalgBasis Φ hΦ hΦs).linearCombination_repr x
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at h1
    simpa using congrArg (fun t : affineSl2Subalg Φ hΦ hΦs ↦ (t : AffineSl2 Φ hΦ hΦs)) h1.symm
  rw [hx, map_sum]; refine (affineSl2Subalg Φ hΦ hΦs).toSubmodule.sum_mem fun o _ ↦ ?_
  rw [map_smul]; refine (affineSl2Subalg Φ hΦ hΦs).toSubmodule.smul_mem _ ?_
  cases o with
  | bot =>
    rw [coe_affineSl2SubalgBasis_bot, affineSl2DegDeriv_kCenter]
    exact (affineSl2Subalg Φ hΦ hΦs).zero_mem
  | coe k =>
    rw [coe_affineSl2SubalgBasis_coe, affineSl2DegDeriv_eLoop]
    exact (affineSl2Subalg Φ hΦ hΦs).toSubmodule.smul_mem _ (eLoop_mem_affineSl2Subalg Φ hΦ hΦs k)

/-- **Remark 5.10 (Whittaker pair property)** (line 1257):
$(\widetilde{\mathfrak{sl}_2}, \mathrm{e} \otimes \mathbb{C}[t, t^{-1}] \oplus
\mathbb{C}\mathbf{k})$ is a Whittaker pair. -/
theorem affineSl2ExtWhittakerPair :
    IsWhittakerPair (AffineSl2Ext Φ hΦ hΦs) (affineSl2ExtSubalg Φ hΦ hΦs) :=
  generic_semiDirect_whittakerPair (affineSl2Subalg Φ hΦ hΦs) (affineSl2DegDeriv Φ hΦ hΦs)
    (affineSl2WhittakerPair Φ hΦ hΦs).1 (affineSl2DegDeriv_mem_affineSl2Subalg Φ hΦ hΦs)
    (lie_affineSl2Subalg_eq_zero Φ hΦ hΦs)

/-- Index type for the complementary submodule $\mathrm{f} \otimes \mathbb{C}[t, t^{-1}] \oplus
\mathrm{h} \otimes \mathbb{C}[t, t^{-1}] \oplus \mathbb{C}\mathbf{d}$ of
$\widetilde{\mathfrak{sl}_2}$, ordered so that $\mathrm{f} < \mathrm{h} < \mathbf{d}$. -/
inductive Sl2ExtComplIdx : Type
  | fIdx (k : ℤ)
  | hIdx (k : ℤ)
  | dIdx
  deriving DecidableEq

noncomputable instance : LinearOrder Sl2ExtComplIdx :=
  LinearOrder.lift'
    (fun
      | .fIdx k => toLex ((0 : Fin 3), k)
      | .hIdx k => toLex (1, k)
      | .dIdx => toLex (2, 0))
    (fun a b h ↦ by cases a <;> cases b <;> simp_all)

@[simp] theorem le_dIdx (i : Sl2ExtComplIdx) : i ≤ .dIdx := by
  have h02 : (0 : Fin 3) < 2 := by decide
  have h12 : (1 : Fin 3) < 2 := by decide
  cases i
  · exact Prod.Lex.toLex_le_toLex.mpr (Or.inl h02)
  · exact Prod.Lex.toLex_le_toLex.mpr (Or.inl h12)
  · exact le_rfl

@[simp] theorem fIdx_lt_hIdx (k l : ℤ) : Sl2ExtComplIdx.fIdx k < .hIdx l :=
  Prod.Lex.toLex_lt_toLex.mpr (Or.inl (show (0 : Fin 3) < 1 by decide))
@[simp] theorem hIdx_lt_dIdx (k : ℤ) : Sl2ExtComplIdx.hIdx k < .dIdx :=
  Prod.Lex.toLex_lt_toLex.mpr (Or.inl (show (1 : Fin 3) < 2 by decide))
@[simp] theorem fIdx_lt_dIdx (k : ℤ) : Sl2ExtComplIdx.fIdx k < .dIdx :=
  Prod.Lex.toLex_lt_toLex.mpr (Or.inl (show (0 : Fin 3) < 2 by decide))

/-- The complementary submodule $\mathfrak{b}_{\mathrm{ext}} =
\mathrm{f} \otimes \mathbb{C}[t, t^{-1}] \oplus \mathrm{h} \otimes \mathbb{C}[t, t^{-1}]
\oplus \mathbb{C}\mathbf{d} \subseteq \widetilde{\mathfrak{sl}_2}$. -/
@[expose] noncomputable def affineSl2ExtCompl : Submodule ℂ (AffineSl2Ext Φ hΦ hΦs) :=
  Submodule.span ℂ
    ({dDerivGen Φ hΦ hΦs} ∪ Set.range (hLoopExt Φ hΦ hΦs) ∪ Set.range (fLoopExt Φ hΦ hΦs))

theorem affineSl2ExtCompl_def :
    affineSl2ExtCompl Φ hΦ hΦs = Submodule.span ℂ
      ({dDerivGen Φ hΦ hΦs} ∪ Set.range (hLoopExt Φ hΦ hΦs) ∪ Set.range (fLoopExt Φ hΦ hΦs)) :=
  rfl

theorem dDerivGen_mem_affineSl2ExtCompl :
    dDerivGen Φ hΦ hΦs ∈ affineSl2ExtCompl Φ hΦ hΦs :=
  Submodule.subset_span (Or.inl (Or.inl rfl))
theorem hLoopExt_mem_affineSl2ExtCompl (k : ℤ) :
    hLoopExt Φ hΦ hΦs k ∈ affineSl2ExtCompl Φ hΦ hΦs :=
  Submodule.subset_span (Or.inl (Or.inr ⟨k, rfl⟩))
theorem fLoopExt_mem_affineSl2ExtCompl (k : ℤ) :
    fLoopExt Φ hΦ hΦs k ∈ affineSl2ExtCompl Φ hΦ hΦs :=
  Submodule.subset_span (Or.inr ⟨k, rfl⟩)

private def isComplExtIdx : AffineSl2Idx ⊕ Unit → Prop
  | Sum.inl (.hIdx _) | Sum.inl (.fIdx _) | Sum.inr () => True
  | Sum.inl (.eIdx _) | Sum.inl .kIdx => False

private lemma affineSl2ExtCompl_eq_span_idx :
    affineSl2ExtCompl Φ hΦ hΦs =
      Submodule.span ℂ (affineSl2ExtBasis Φ hΦ hΦs '' {i | isComplExtIdx i}) := by
  apply le_antisymm
  · rw [affineSl2ExtCompl, Submodule.span_le]; rintro _ ((rfl | ⟨k, rfl⟩) | ⟨k, rfl⟩)
    · exact Submodule.subset_span ⟨Sum.inr (), trivial, affineSl2ExtBasis_inr Φ hΦ hΦs⟩
    · exact Submodule.subset_span
        ⟨Sum.inl (.hIdx k), trivial, affineSl2ExtBasis_inl_hIdx Φ hΦ hΦs k⟩
    · exact Submodule.subset_span
        ⟨Sum.inl (.fIdx k), trivial, affineSl2ExtBasis_inl_fIdx Φ hΦ hΦs k⟩
  · rw [Submodule.span_le]; rintro _ ⟨i, hi, rfl⟩; rcases i with i | ⟨⟩
    · cases i with
      | hIdx k => rw [affineSl2ExtBasis_inl_hIdx]; exact hLoopExt_mem_affineSl2ExtCompl Φ hΦ hΦs k
      | fIdx k => rw [affineSl2ExtBasis_inl_fIdx]; exact fLoopExt_mem_affineSl2ExtCompl Φ hΦ hΦs k
      | eIdx _ | kIdx => exact absurd hi id
    · rw [affineSl2ExtBasis_inr]; exact dDerivGen_mem_affineSl2ExtCompl Φ hΦ hΦs

private lemma affineSl2ExtSubalg_eq_span_compl_idx :
    (affineSl2ExtSubalg Φ hΦ hΦs : Submodule ℂ (AffineSl2Ext Φ hΦ hΦs)) =
      Submodule.span ℂ (affineSl2ExtBasis Φ hΦ hΦs '' {i | ¬ isComplExtIdx i}) := by
  apply le_antisymm
  · rintro _ ⟨y, hy, rfl⟩
    have hy_eq : y = ∑ o ∈ ((affineSl2SubalgBasis Φ hΦ hΦs).repr ⟨y, hy⟩).support,
        ((affineSl2SubalgBasis Φ hΦ hΦs).repr ⟨y, hy⟩ o) •
          (affineSl2SubalgBasis Φ hΦ hΦs o : AffineSl2 Φ hΦ hΦs) := by
      have h1 := (affineSl2SubalgBasis Φ hΦ hΦs).linearCombination_repr ⟨y, hy⟩
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at h1
      simpa using congrArg (fun t : affineSl2Subalg Φ hΦ hΦs ↦ (t : AffineSl2 Φ hΦ hΦs)) h1.symm
    change inlExt Φ hΦ hΦs y ∈ _; rw [hy_eq, map_sum]
    refine Submodule.sum_mem _ fun o _ ↦ ?_; rw [map_smul]; refine Submodule.smul_mem _ _ ?_
    cases o with
    | bot =>
      rw [coe_affineSl2SubalgBasis_bot]; exact Submodule.subset_span
        ⟨Sum.inl .kIdx, by simp [isComplExtIdx], affineSl2ExtBasis_inl_kIdx Φ hΦ hΦs⟩
    | coe k =>
      rw [coe_affineSl2SubalgBasis_coe]; exact Submodule.subset_span
        ⟨Sum.inl (.eIdx k), by simp [isComplExtIdx], affineSl2ExtBasis_inl_eIdx Φ hΦ hΦs k⟩
  · rw [Submodule.span_le]; rintro _ ⟨i, hi, rfl⟩; rcases i with i | ⟨⟩
    · cases i with
      | eIdx k => rw [affineSl2ExtBasis_inl_eIdx]; exact eLoopExt_mem_affineSl2ExtSubalg Φ hΦ hΦs k
      | kIdx => rw [affineSl2ExtBasis_inl_kIdx]; exact kCenterExt_mem_affineSl2ExtSubalg Φ hΦ hΦs
      | hIdx _ | fIdx _ => exact absurd trivial hi
    · exact absurd trivial hi

/-- Direct sum decomposition $\widetilde{\mathfrak{sl}_2} = \mathfrak{b}_{\mathrm{ext}} \oplus
\mathfrak{a}$. -/
theorem isCompl_affineSl2ExtCompl_subalg :
    IsCompl (affineSl2ExtCompl Φ hΦ hΦs)
      (affineSl2ExtSubalg Φ hΦ hΦs : Submodule ℂ (AffineSl2Ext Φ hΦ hΦs)) := by
  rw [affineSl2ExtCompl_eq_span_idx, affineSl2ExtSubalg_eq_span_compl_idx]
  exact generic_isCompl_basis_span_compl (affineSl2ExtBasis Φ hΦ hΦs) {i | isComplExtIdx i}

/-- Ordered `ℂ`-basis of the complement $\mathfrak{b}_{\mathrm{ext}} \subseteq
\widetilde{\mathfrak{sl}_2}$ indexed by `Sl2ExtComplIdx`. -/
noncomputable def affineSl2ExtComplBasis :
    Module.Basis Sl2ExtComplIdx ℂ (affineSl2ExtCompl Φ hΦ hΦs) :=
  let eSub := generic_basisOfSubmoduleSpan (affineSl2ExtBasis Φ hΦ hΦs) {i | isComplExtIdx i}
  let eDom : Sl2ExtComplIdx ≃ {i | isComplExtIdx i} :=
    { toFun := fun p ↦ match p with
        | .fIdx k => ⟨Sum.inl (.fIdx k), trivial⟩
        | .hIdx k => ⟨Sum.inl (.hIdx k), trivial⟩
        | .dIdx => ⟨Sum.inr (), trivial⟩
      invFun := fun i ↦ match i.1 with
        | Sum.inl (.fIdx k) => .fIdx k | Sum.inl (.hIdx k) => .hIdx k | _ => .dIdx
      left_inv := fun p ↦ by cases p <;> rfl
      right_inv := fun ⟨i, hi⟩ ↦ by
        rcases i with i | ⟨⟩
        · cases i <;> simp [isComplExtIdx] at hi ⊢
        · rfl }
  (eSub.reindex eDom.symm).map
    (LinearEquiv.ofEq _ _ (affineSl2ExtCompl_eq_span_idx Φ hΦ hΦs).symm)

@[simp] theorem coe_affineSl2ExtComplBasis_fIdx (k : ℤ) :
    (affineSl2ExtComplBasis Φ hΦ hΦs (.fIdx k) : AffineSl2Ext Φ hΦ hΦs) =
      fLoopExt Φ hΦ hΦs k := by
  rw [affineSl2ExtComplBasis, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    Module.Basis.reindex_apply, Equiv.symm_symm, coe_generic_basisOfSubmoduleSpan]
  exact affineSl2ExtBasis_inl_fIdx Φ hΦ hΦs k

@[simp] theorem coe_affineSl2ExtComplBasis_hIdx (k : ℤ) :
    (affineSl2ExtComplBasis Φ hΦ hΦs (.hIdx k) : AffineSl2Ext Φ hΦ hΦs) =
      hLoopExt Φ hΦ hΦs k := by
  rw [affineSl2ExtComplBasis, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    Module.Basis.reindex_apply, Equiv.symm_symm, coe_generic_basisOfSubmoduleSpan]
  exact affineSl2ExtBasis_inl_hIdx Φ hΦ hΦs k

@[simp] theorem coe_affineSl2ExtComplBasis_dIdx :
    (affineSl2ExtComplBasis Φ hΦ hΦs .dIdx : AffineSl2Ext Φ hΦ hΦs) = dDerivGen Φ hΦ hΦs := by
  rw [affineSl2ExtComplBasis, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    Module.Basis.reindex_apply, Equiv.symm_symm, coe_generic_basisOfSubmoduleSpan]
  exact affineSl2ExtBasis_inr Φ hΦ hΦs

/-- Ordered `ℂ`-basis of $\mathfrak{a} = \mathrm{e} \otimes \mathbb{C}[t, t^{-1}] \oplus
\mathbb{C}\mathbf{k} \subseteq \widetilde{\mathfrak{sl}_2}$ indexed by `WithBot ℤ`. -/
noncomputable def affineSl2ExtSubalgBasis :
    Module.Basis (WithBot ℤ) ℂ (affineSl2ExtSubalg Φ hΦ hΦs) :=
  let eSub := generic_basisOfSubmoduleSpan (affineSl2ExtBasis Φ hΦ hΦs) {i | ¬ isComplExtIdx i}
  let eDom : WithBot ℤ ≃ {i | ¬ isComplExtIdx i} :=
    { toFun := fun o ↦ match o with
        | ⊥ => ⟨Sum.inl .kIdx, by simp [isComplExtIdx]⟩
        | (k : ℤ) => ⟨Sum.inl (.eIdx k), by simp [isComplExtIdx]⟩
      invFun := fun i ↦ match i.1 with | Sum.inl (.eIdx k) => (k : WithBot ℤ) | _ => ⊥
      left_inv := fun o ↦ by cases o <;> rfl
      right_inv := fun ⟨i, hi⟩ ↦ by
        rcases i with i | ⟨⟩
        · cases i <;> simp [isComplExtIdx] at hi ⊢
        · simp [isComplExtIdx] at hi }
  (eSub.reindex eDom.symm).map
    (LinearEquiv.ofEq _ _ (affineSl2ExtSubalg_eq_span_compl_idx Φ hΦ hΦs).symm)

@[simp] theorem coe_affineSl2ExtSubalgBasis_bot :
    (affineSl2ExtSubalgBasis Φ hΦ hΦs ⊥ : AffineSl2Ext Φ hΦ hΦs) = kCenterExt Φ hΦ hΦs := by
  rw [affineSl2ExtSubalgBasis, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    Module.Basis.reindex_apply, Equiv.symm_symm, coe_generic_basisOfSubmoduleSpan]
  exact affineSl2ExtBasis_inl_kIdx Φ hΦ hΦs

@[simp] theorem coe_affineSl2ExtSubalgBasis_coe (k : ℤ) :
    (affineSl2ExtSubalgBasis Φ hΦ hΦs (k : WithBot ℤ) : AffineSl2Ext Φ hΦ hΦs) =
      eLoopExt Φ hΦ hΦs k := by
  rw [affineSl2ExtSubalgBasis, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    Module.Basis.reindex_apply, Equiv.symm_symm, coe_generic_basisOfSubmoduleSpan]
  exact affineSl2ExtBasis_inl_eIdx Φ hΦ hΦs k

/-- The Whittaker function on $\mathfrak{a} \subseteq \widetilde{\mathfrak{sl}_2}$
determined by $\phi \in \mathcal{A}^*$ and $\dot{k} \in \mathbb{C}$ via
$\mathrm{e} \otimes t^k \mapsto \phi(t^k)$ and $\mathbf{k} \mapsto \dot{k}$. -/
noncomputable def affineSl2ExtWhittakerFun (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ) :
    WhittakerFunction (affineSl2ExtSubalg Φ hΦ hΦs) :=
  WhittakerFunction.mkOfLinear
    ((affineSl2ExtSubalgBasis Φ hΦ hΦs).constr ℂ fun
      | ⊥ => kDot | (k : ℤ) => φ (LaurentPolynomial.T k))
    fun x y ↦ by rw [lie_affineSl2ExtSubalg_eq_zero, map_zero]

@[simp] theorem affineSl2ExtWhittakerFun_apply_kCenterExt (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ) :
    (affineSl2ExtWhittakerFun Φ hΦ hΦs φ kDot).apply
        ⟨kCenterExt Φ hΦ hΦs, kCenterExt_mem_affineSl2ExtSubalg Φ hΦ hΦs⟩ = kDot := by
  rw [show (⟨kCenterExt Φ hΦ hΦs, kCenterExt_mem_affineSl2ExtSubalg Φ hΦ hΦs⟩ :
      affineSl2ExtSubalg Φ hΦ hΦs) = affineSl2ExtSubalgBasis Φ hΦ hΦs ⊥ from
      Subtype.ext (coe_affineSl2ExtSubalgBasis_bot Φ hΦ hΦs).symm,
    affineSl2ExtWhittakerFun, WhittakerFunction.mkOfLinear_apply, Module.Basis.constr_basis]

@[simp] theorem affineSl2ExtWhittakerFun_apply_eLoopExt (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ)
    (k : ℤ) :
    (affineSl2ExtWhittakerFun Φ hΦ hΦs φ kDot).apply
        ⟨eLoopExt Φ hΦ hΦs k, eLoopExt_mem_affineSl2ExtSubalg Φ hΦ hΦs k⟩ =
      φ (LaurentPolynomial.T k) := by
  rw [show (⟨eLoopExt Φ hΦ hΦs k, eLoopExt_mem_affineSl2ExtSubalg Φ hΦ hΦs k⟩ :
      affineSl2ExtSubalg Φ hΦ hΦs) = affineSl2ExtSubalgBasis Φ hΦ hΦs (k : WithBot ℤ) from
      Subtype.ext (coe_affineSl2ExtSubalgBasis_coe Φ hΦ hΦs k).symm,
    affineSl2ExtWhittakerFun, WhittakerFunction.mkOfLinear_apply, Module.Basis.constr_basis]

/-- The PBW basis of $W(\widetilde{\mathfrak{sl}_2}, \phi, \dot{k})$ indexed by
`Sl2ExtComplIdx →₀ ℕ`. -/
noncomputable def affineSl2ExtPBWBasis (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ) :
    Module.Basis (Sl2ExtComplIdx →₀ ℕ) ℂ
      (UniversalWhittakerModule (affineSl2ExtSubalg Φ hΦ hΦs)
        (affineSl2ExtWhittakerFun Φ hΦ hΦs φ kDot)) :=
  pbwBasisVec (affineSl2ExtSubalg Φ hΦ hΦs) (affineSl2ExtWhittakerFun Φ hΦ hΦs φ kDot)
    (isCompl_affineSl2ExtCompl_subalg Φ hΦ hΦs)
    (affineSl2ExtComplBasis Φ hΦ hΦs) (affineSl2ExtSubalgBasis Φ hΦ hΦs)

theorem affineSl2ExtPBWBasis_apply (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ) (α : Sl2ExtComplIdx →₀ ℕ) :
    affineSl2ExtPBWBasis Φ hΦ hΦs φ kDot α =
      pbwMonomial ℂ (AffineSl2Ext Φ hΦ hΦs)
          (fun i ↦ (affineSl2ExtComplBasis Φ hΦ hΦs i : AffineSl2Ext Φ hΦ hΦs))
          (α.toMultiset.sort (· ≤ ·)) •
        whittakerGen (affineSl2ExtSubalg Φ hΦ hΦs) (affineSl2ExtWhittakerFun Φ hΦ hΦs φ kDot) :=
  pbwBasisVec_apply (affineSl2ExtSubalg Φ hΦ hΦs) (affineSl2ExtWhittakerFun Φ hΦ hΦs φ kDot)
    (isCompl_affineSl2ExtCompl_subalg Φ hΦ hΦs)
    (affineSl2ExtComplBasis Φ hΦ hΦs) (affineSl2ExtSubalgBasis Φ hΦ hΦs) α

@[simp] theorem affineSl2ExtPBWBasis_zero (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ) :
    affineSl2ExtPBWBasis Φ hΦ hΦs φ kDot 0 =
      whittakerGen (affineSl2ExtSubalg Φ hΦ hΦs) (affineSl2ExtWhittakerFun Φ hΦ hΦs φ kDot) :=
  pbwBasisVec_zero (affineSl2ExtSubalg Φ hΦ hΦs) (affineSl2ExtWhittakerFun Φ hΦ hΦs φ kDot)
    (isCompl_affineSl2ExtCompl_subalg Φ hΦ hΦs)
    (affineSl2ExtComplBasis Φ hΦ hΦs) (affineSl2ExtSubalgBasis Φ hΦ hΦs)

end AffineSl2ExtSetup

/-! ### 4. General Reducibility Engine for $W(\widetilde{\mathfrak{sl}_2}, \phi, \dot{k})$ -/

section ReducibilityEngine

private lemma generic_pbwMonomial_sort_append_max_smul
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] (a : LieSubalgebra ℂ L) (ψ : WhittakerFunction a)
    {b : Submodule ℂ L} (hcompl : IsCompl b (a : Submodule ℂ L))
    {ι_b ι_a : Type*} [LinearOrder ι_b] [LinearOrder ι_a]
    (e_b : Module.Basis ι_b ℂ b) (e_a : Module.Basis ι_a ℂ a)
    (d_idx : ι_b) (hd_max : ∀ i : ι_b, i ≤ d_idx) (α : ι_b →₀ ℕ) :
    pbwMonomial ℂ L (fun i ↦ (e_b i : L)) (α.toMultiset.sort (· ≤ ·)) •
        (UniversalEnvelopingAlgebra.ι ℂ (e_b d_idx : L) • whittakerGen a ψ) =
      pbwBasisVec a ψ hcompl e_b e_a (α + Finsupp.single d_idx 1) := by
  let w : List ι_b := α.toMultiset.sort (· ≤ ·) ++ [d_idx]
  have hw_pair : w.Pairwise (· ≤ ·) :=
    List.pairwise_append.mpr ⟨Multiset.pairwise_sort α.toMultiset (· ≤ ·),
      List.pairwise_singleton _ d_idx, fun x _ y hy ↦ (List.mem_singleton.mp hy) ▸ hd_max x⟩
  have hw_perm : ((α + Finsupp.single d_idx 1).toMultiset.sort (· ≤ ·)).Perm w := by
    have hms : (α + Finsupp.single d_idx 1).toMultiset = (w : Multiset ι_b) := by
      dsimp only [w]; rw [Finsupp.toMultiset_add, Finsupp.toMultiset_single, one_nsmul,
        ← Multiset.coe_add, Multiset.sort_eq, Multiset.coe_singleton]
    exact Multiset.coe_eq_coe.mp ((Multiset.sort_eq _ (· ≤ ·)).trans hms)
  rw [pbwBasisVec_apply, generic_pairwise_perm_eq (Multiset.pairwise_sort _ _) hw_pair hw_perm]
  dsimp only [w]; rw [pbwMonomial_append, pbwMonomial_cons, pbwMonomial_nil, mul_one, mul_smul]

private lemma generic_pbwMonomial_sort_append_smul_eq
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] (a : LieSubalgebra ℂ L) (ψ : WhittakerFunction a)
    {b : Submodule ℂ L} (hcompl : IsCompl b (a : Submodule ℂ L))
    {ι_b ι_a : Type*} [LinearOrder ι_b] [LinearOrder ι_a]
    (e_b : Module.Basis ι_b ℂ b) (e_a : Module.Basis ι_a ℂ a)
    (h_idx : ι_b) (α : ι_b →₀ ℕ) :
    ∃ err : UniversalWhittakerModule a ψ,
      err ∈ Submodule.span ℂ {v | ∃ γ : ι_b →₀ ℕ,
        γ.degree < α.degree + 1 ∧ v = pbwBasisVec a ψ hcompl e_b e_a γ} ∧
      pbwMonomial ℂ L (fun i ↦ (e_b i : L)) (α.toMultiset.sort (· ≤ ·)) •
          (UniversalEnvelopingAlgebra.ι ℂ (e_b h_idx : L) • whittakerGen a ψ) =
        pbwBasisVec a ψ hcompl e_b e_a (α + Finsupp.single h_idx 1) + err := by
  classical
  let w : List ι_b := α.toMultiset.sort (· ≤ ·) ++ [h_idx]
  let β : ι_b →₀ ℕ := α + Finsupp.single h_idx 1
  have hw_len : w.length = α.degree + 1 := by
    rw [List.length_append, List.length_singleton, Multiset.length_sort,
      Finsupp.card_toMultiset_eq_degree]
  have hw_perm : (β.toMultiset.sort (· ≤ ·)).Perm w := by
    have hms : β.toMultiset = (w : Multiset ι_b) := by
      dsimp only [β, w]; rw [Finsupp.toMultiset_add, Finsupp.toMultiset_single, one_nsmul,
        ← Multiset.coe_add, Multiset.sort_eq, Multiset.coe_singleton]
    exact Multiset.coe_eq_coe.mp ((Multiset.sort_eq _ (· ≤ ·)).trans hms)
  have hsort_eq : β.toMultiset.sort (· ≤ ·) = w.insertionSort (· ≤ ·) :=
    generic_pairwise_perm_eq (Multiset.pairwise_sort _ _) (List.pairwise_insertionSort _ _)
      (hw_perm.trans (List.perm_insertionSort _ _).symm)
  let diff : UniversalEnvelopingAlgebra ℂ L :=
    pbwMonomial ℂ L (fun i ↦ (e_b i : L)) w -
      pbwMonomial ℂ L (fun i ↦ (e_b i : L)) (w.insertionSort (· ≤ ·))
  have hdiff_filt : diff ∈ pbwFiltration ℂ L α.degree := by
    have hmem := pbwMonomial_sub_insertionSort_mem_pbwFiltrationPrevious ℂ L
      (· ≤ ·) (fun i ↦ (e_b i : L)) w
    rwa [hw_len, pbwFiltrationPrevious_succ] at hmem
  let relB := LieSubalgebra.relativePBWBasis a hcompl e_b e_a
  have hdeg_le := (LieSubalgebra.mem_pbwFiltration_iff_relativePBWBasis_repr
    a hcompl e_b e_a).mp hdiff_filt
  have hdiff_smul : diff • whittakerGen a ψ ∈ Submodule.span ℂ {v | ∃ γ : ι_b →₀ ℕ,
      γ.degree < α.degree + 1 ∧ v = pbwBasisVec a ψ hcompl e_b e_a γ} := by
    have hdiff_exp : diff = ∑ p ∈ (relB.repr diff).support, (relB.repr diff p) • relB p := by
      conv_lhs => rw [← relB.linearCombination_repr diff, Finsupp.linearCombination_apply]
      rfl
    rw [hdiff_exp, Finset.sum_smul]; refine Submodule.sum_mem _ fun p hp ↦ ?_
    rw [smul_assoc, LieSubalgebra.relativePBWBasis_apply, mul_smul,
      generic_map_incl_smul_whittakerGen a ψ (whittakerGen a ψ)
        (whittakerGen_mem_whittakerSpace a ψ),
      smul_comm (pbwMonomial ℂ L (fun i ↦ (e_b i : L)) _) (ψ.toAlgebraHom (e_a.pbwBasis p.2)),
      ← pbwBasisVec_apply a ψ hcompl e_b e_a p.1]
    have h1 := hdeg_le p hp
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (Submodule.subset_span ⟨p.1, by omega, rfl⟩))
  refine ⟨diff • whittakerGen a ψ, hdiff_smul, ?_⟩
  rw [pbwBasisVec_apply, hsort_eq, ← add_smul, ← mul_smul]
  have hmul : pbwMonomial ℂ L (fun i ↦ (e_b i : L)) (α.toMultiset.sort (· ≤ ·)) *
      UniversalEnvelopingAlgebra.ι ℂ (e_b h_idx : L) =
      pbwMonomial ℂ L (fun i ↦ (e_b i : L)) w := by
    dsimp only [w]; rw [pbwMonomial_append, pbwMonomial_cons, pbwMonomial_nil, mul_one]
  rw [hmul]; simp [diff]

private lemma generic_isReducible_of_dMax_sub
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] (a : LieSubalgebra ℂ L) (ψ : WhittakerFunction a)
    {b : Submodule ℂ L} (hcompl : IsCompl b (a : Submodule ℂ L))
    {ι_b ι_a : Type*} [LinearOrder ι_b] [LinearOrder ι_a]
    (e_b : Module.Basis ι_b ℂ b) (e_a : Module.Basis ι_a ℂ a)
    (d_idx h_idx : ι_b) (hd_max : ∀ i : ι_b, i ≤ d_idx) (hh_ne : h_idx ≠ d_idx) (c : ℂ)
    (hu_whit :
      ((2 : ℂ) • (UniversalEnvelopingAlgebra.ι ℂ (e_b d_idx : L) • whittakerGen a ψ) -
          c • (UniversalEnvelopingAlgebra.ι ℂ (e_b h_idx : L) • whittakerGen a ψ)) ∈
        whittakerSpace a ψ (UniversalWhittakerModule a ψ)) :
    ¬ LieModule.IsIrreducible ℂ L (UniversalWhittakerModule a ψ) := by
  classical
  let B := pbwBasisVec a ψ hcompl e_b e_a
  let u : UniversalWhittakerModule a ψ :=
    (2 : ℂ) • (UniversalEnvelopingAlgebra.ι ℂ (e_b d_idx : L) • whittakerGen a ψ) -
      c • (UniversalEnvelopingAlgebra.ι ℂ (e_b h_idx : L) • whittakerGen a ψ)
  have hsingle_vec : ∀ i : ι_b,
      UniversalEnvelopingAlgebra.ι ℂ (e_b i : L) • whittakerGen a ψ = B (Finsupp.single i 1) :=
    fun i ↦ by
      simp [B, pbwBasisVec_apply, Finsupp.toMultiset_single, pbwMonomial_cons, pbwMonomial_nil]
  have hu_ne : u ≠ 0 := by
    intro hu0; have hcoord := congrArg (fun v ↦ (B.repr v) (Finsupp.single d_idx 1)) hu0
    dsimp only [u] at hcoord
    rw [hsingle_vec d_idx, hsingle_vec h_idx, generic_repr_sub_apply, generic_repr_smul_apply,
      generic_repr_smul_apply, generic_repr_self_eq_one,
      generic_repr_self_eq_zero B
        (fun h ↦ hh_ne ((Finsupp.single_left_inj (by norm_num : (1 : ℕ) ≠ 0)).mp h)),
      map_zero, Finsupp.zero_apply] at hcoord
    norm_num at hcoord
  intro hirr
  have : Nontrivial (UniversalWhittakerModule a ψ) := ⟨⟨u, 0, hu_ne⟩⟩
  have hspan_top : LieSubmodule.lieSpan ℂ L ({u} : Set (UniversalWhittakerModule a ψ)) = ⊤ := by
    refine (hirr.eq_bot_or_eq_top _).resolve_left fun hbot ↦ ?_
    have hmem : u ∈ LieSubmodule.lieSpan ℂ L ({u} : Set (UniversalWhittakerModule a ψ)) :=
      LieSubmodule.subset_lieSpan (Set.mem_singleton u)
    rw [hbot] at hmem; exact hu_ne hmem
  let M_sub : Submodule ℂ (UniversalWhittakerModule a ψ) :=
    Submodule.span ℂ {v | ∃ α : ι_b →₀ ℕ,
      v = pbwMonomial ℂ L (fun i ↦ (e_b i : L)) (α.toMultiset.sort (· ≤ ·)) • u}
  have hM_le : (LieSubmodule.lieSpan ℂ L {u} : Submodule ℂ (UniversalWhittakerModule a ψ)) ≤
      M_sub := by
    let M_lie : LieSubmodule ℂ L (UniversalWhittakerModule a ψ) :=
      { toSubmodule := M_sub
        lie_mem := by
          intro y w hw
          have hy_mul : ∀ X : UniversalEnvelopingAlgebra ℂ L, X • u ∈ M_sub := by
            intro X; let relB := LieSubalgebra.relativePBWBasis a hcompl e_b e_a
            have hX : X = ∑ p ∈ (relB.repr X).support, (relB.repr X p) • relB p := by
              conv_lhs => rw [← relB.linearCombination_repr X, Finsupp.linearCombination_apply]
              rfl
            rw [hX, Finset.sum_smul]; refine Submodule.sum_mem M_sub fun p _ ↦ ?_
            rw [smul_assoc, LieSubalgebra.relativePBWBasis_apply, mul_smul,
              generic_map_incl_smul_whittakerGen a ψ u hu_whit,
              smul_comm (pbwMonomial ℂ L (fun i ↦ (e_b i : L)) _)
                (ψ.toAlgebraHom (e_a.pbwBasis p.2)), ← mul_smul]
            exact Submodule.smul_mem M_sub ((relB.repr X) p * ψ.toAlgebraHom (e_a.pbwBasis p.2))
              (Submodule.subset_span ⟨p.1, rfl⟩)
          induction hw using Submodule.span_induction with
          | mem _ hα =>
            rcases hα with ⟨α, rfl⟩
            change ⁅y, pbwMonomial ℂ L (fun i ↦ (e_b i : L)) (α.toMultiset.sort (· ≤ ·)) • u⁆ ∈
              M_sub
            rw [TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket, ← mul_smul]
            exact hy_mul _
          | zero => simp
          | add _ _ _ _ ih₁ ih₂ => rw [lie_add]; exact Submodule.add_mem M_sub ih₁ ih₂
          | smul s _ _ ih => rw [lie_smul]; exact Submodule.smul_mem M_sub s ih }
    exact (LieSubmodule.lieSpan_le (N := M_lie)).mpr (Set.singleton_subset_iff.mpr
      (Submodule.subset_span ⟨0, by simp [Finsupp.toMultiset_zero, pbwMonomial_nil]⟩))
  have hgen_mem : whittakerGen a ψ ∈ M_sub := hM_le (by rw [hspan_top]; trivial)
  rw [Submodule.mem_span_set] at hgen_mem; obtain ⟨f, hf_supp, hf_eq⟩ := hgen_mem
  let mapVec (α : ι_b →₀ ℕ) : UniversalWhittakerModule a ψ :=
    pbwMonomial ℂ L (fun i ↦ (e_b i : L)) (α.toMultiset.sort (· ≤ ·)) • u
  let α_of (v : UniversalWhittakerModule a ψ) : ι_b →₀ ℕ :=
    if hv : v ∈ f.support then Classical.choose (hf_supp hv) else 0
  let g (α : ι_b →₀ ℕ) : ℂ := ∑ v ∈ f.support with α_of v = α, f v
  let S : Finset (ι_b →₀ ℕ) := (f.support.image α_of).filter (fun α ↦ g α ≠ 0)
  have hg_eq : ∑ α ∈ S, g α • mapVec α = whittakerGen a ψ := by
    have hfilt : ∑ α ∈ S, g α • mapVec α = ∑ α ∈ f.support.image α_of, g α • mapVec α :=
      Finset.sum_subset (Finset.filter_subset _ _) fun α _ hnot ↦ by
        have hg0 : g α = 0 := by_contra fun hne ↦ hnot (Finset.mem_filter.mpr ⟨‹_›, hne⟩)
        simp [hg0]
    rw [hfilt]
    have hfib : (∑ α ∈ f.support.image α_of, g α • mapVec α) =
        ∑ α ∈ f.support.image α_of, ∑ v ∈ f.support with α_of v = α, f v • mapVec (α_of v) :=
      Finset.sum_congr rfl fun α _ ↦ by
        dsimp only [g]; rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2]
    rw [hfib, Finset.sum_fiberwise_of_maps_to (fun v hv ↦ Finset.mem_image_of_mem α_of hv)]
    have hident : ∑ v ∈ f.support, f v • mapVec (α_of v) = ∑ v ∈ f.support, f v • v :=
      Finset.sum_congr rfl fun v hv ↦ congrArg (f v • ·) (by
        simp only [α_of, hv, ↓reduceDIte]; exact (Classical.choose_spec (hf_supp hv)).symm)
    rw [hident]; exact hf_eq
  have hS : S.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact B.ne_zero 0 ((pbwBasisVec_zero a ψ hcompl e_b e_a).trans
      (by rw [← hg_eq, hemp, Finset.sum_empty]))
  let D_max : ℕ := S.sup Finsupp.degree
  let S_top : Finset (ι_b →₀ ℕ) := S.filter (fun α ↦ α.degree = D_max)
  have hS_top : S_top.Nonempty := by
    obtain ⟨α, hαS, hαeq⟩ := Finset.exists_mem_eq_sup S hS Finsupp.degree
    exact ⟨α, Finset.mem_filter.mpr ⟨hαS, hαeq.symm⟩⟩
  obtain ⟨α₁, hα₁_top, hα₁_max⟩ := Finset.exists_max_image S_top (fun α ↦ α d_idx) hS_top
  have hα₁S : α₁ ∈ S := (Finset.mem_filter.mp hα₁_top).1
  have hα₁D : α₁.degree = D_max := (Finset.mem_filter.mp hα₁_top).2
  have hgα₁ : g α₁ ≠ 0 := (Finset.mem_filter.mp hα₁S).2
  let γ₁ : ι_b →₀ ℕ := α₁ + Finsupp.single d_idx 1
  have hdeg_γ₁ : γ₁.degree = D_max + 1 := by simp [γ₁, map_add, Finsupp.degree_single, hα₁D]
  have hgen_γ₁ : (B.repr (whittakerGen a ψ)) γ₁ = 0 := by
    rw [← pbwBasisVec_zero a ψ hcompl e_b e_a]; change (B.repr (B 0)) γ₁ = 0
    exact generic_repr_self_eq_zero B fun h ↦ by
      have hd := congrArg Finsupp.degree h; rw [map_zero, hdeg_γ₁] at hd; omega
  have hcoord := congrArg (fun v ↦ (B.repr v) γ₁) hg_eq
  rw [hgen_γ₁, map_sum, finsupp_finset_sum_apply] at hcoord
  have hterm : ∀ α ∈ S, (B.repr (g α • mapVec α)) γ₁ = if α = α₁ then g α₁ * 2 else 0 := by
    intro α hαS; have hα_le : α.degree ≤ D_max := Finset.le_sup hαS; dsimp only [mapVec, u]
    rw [smul_sub, smul_sub, smul_comm (pbwMonomial ℂ L (fun i ↦ (e_b i : L)) _) (2 : ℂ),
      smul_comm (pbwMonomial ℂ L (fun i ↦ (e_b i : L)) _) c, smul_smul (g α) (2 : ℂ),
      smul_smul (g α) c, generic_repr_sub_apply, generic_repr_smul_apply, generic_repr_smul_apply,
      generic_pbwMonomial_sort_append_max_smul a ψ hcompl e_b e_a d_idx hd_max α]
    obtain ⟨err, herr_mem, herr_eq⟩ :=
      generic_pbwMonomial_sort_append_smul_eq a ψ hcompl e_b e_a h_idx α
    rw [herr_eq, generic_repr_add_apply]
    have herr_γ₁ : (B.repr err) γ₁ = 0 := by
      refine Submodule.span_induction (p := fun v _ ↦ (B.repr v) γ₁ = 0) ?_
        (by simp) (fun v₁ v₂ _ _ h1 h2 ↦ by rw [generic_repr_add_apply, h1, h2, add_zero])
        (fun s v _ h1 ↦ by rw [generic_repr_smul_apply, h1, mul_zero]) herr_mem
      rintro _ ⟨γ, hγ, rfl⟩; exact generic_repr_self_eq_zero B (fun h ↦ by subst h; omega)
    have hh_ne_γ₁ : α + Finsupp.single h_idx 1 ≠ γ₁ := fun heq ↦ by
      have hdeg := congrArg Finsupp.degree heq
      rw [map_add, Finsupp.degree_single, hdeg_γ₁] at hdeg
      have hd_le := hα₁_max α (Finset.mem_filter.mpr ⟨hαS, by omega⟩)
      have hval := congrArg (fun f : ι_b →₀ ℕ ↦ f d_idx) heq
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hh_ne.symm, add_zero] at hval
      dsimp only [γ₁] at hval; rw [Finsupp.add_apply, Finsupp.single_eq_same] at hval; omega
    rw [herr_γ₁, add_zero, generic_repr_self_eq_zero B hh_ne_γ₁, mul_zero, sub_zero]
    by_cases hαeq : α = α₁
    · subst hαeq
      have h1 : (B.repr (pbwBasisVec a ψ hcompl e_b e_a (α + Finsupp.single d_idx 1))) γ₁ = 1 :=
        generic_repr_self_eq_one B γ₁
      rw [h1, mul_one, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · have h0 : (B.repr (pbwBasisVec a ψ hcompl e_b e_a (α + Finsupp.single d_idx 1))) γ₁ = 0 :=
        generic_repr_self_eq_zero B fun h ↦ hαeq (add_right_cancel h)
      rw [h0, mul_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hαeq]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S α₁,
    ite_eq_left_iff.mpr fun h ↦ absurd hα₁S h] at hcoord
  exact absurd hcoord (mul_ne_zero hgα₁ (by norm_num))

theorem pbwMonomial_sort_smul_dDerivGen_eq
    (Φ : LinearMap.BilinForm ℂ Sl2) (hΦ : Φ.lieInvariant Sl2) (hΦs : Φ.IsSymm)
    (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ) (α : Sl2ExtComplIdx →₀ ℕ) :
    pbwMonomial ℂ (AffineSl2Ext Φ hΦ hΦs)
        (fun i ↦ (affineSl2ExtComplBasis Φ hΦ hΦs i : AffineSl2Ext Φ hΦ hΦs))
        (α.toMultiset.sort (· ≤ ·)) •
        (UniversalEnvelopingAlgebra.ι ℂ (dDerivGen Φ hΦ hΦs) •
          whittakerGen (affineSl2ExtSubalg Φ hΦ hΦs)
            (affineSl2ExtWhittakerFun Φ hΦ hΦs φ kDot)) =
      affineSl2ExtPBWBasis Φ hΦ hΦs φ kDot (α + Finsupp.single .dIdx 1) := by
  rw [← coe_affineSl2ExtComplBasis_dIdx Φ hΦ hΦs]
  exact generic_pbwMonomial_sort_append_max_smul (affineSl2ExtSubalg Φ hΦ hΦs)
    (affineSl2ExtWhittakerFun Φ hΦ hΦs φ kDot) (isCompl_affineSl2ExtCompl_subalg Φ hΦ hΦs)
    (affineSl2ExtComplBasis Φ hΦ hΦs) (affineSl2ExtSubalgBasis Φ hΦ hΦs) .dIdx le_dIdx α

theorem pbwMonomial_sort_smul_hLoopExt_neg_one_eq
    (Φ : LinearMap.BilinForm ℂ Sl2) (hΦ : Φ.lieInvariant Sl2) (hΦs : Φ.IsSymm)
    (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ) (α : Sl2ExtComplIdx →₀ ℕ) :
    ∃ err : UniversalWhittakerModule (affineSl2ExtSubalg Φ hΦ hΦs)
        (affineSl2ExtWhittakerFun Φ hΦ hΦs φ kDot),
      err ∈ Submodule.span ℂ {v | ∃ γ : Sl2ExtComplIdx →₀ ℕ,
        γ.degree < α.degree + 1 ∧ v = affineSl2ExtPBWBasis Φ hΦ hΦs φ kDot γ} ∧
      pbwMonomial ℂ (AffineSl2Ext Φ hΦ hΦs)
          (fun i ↦ (affineSl2ExtComplBasis Φ hΦ hΦs i : AffineSl2Ext Φ hΦ hΦs))
          (α.toMultiset.sort (· ≤ ·)) •
          (UniversalEnvelopingAlgebra.ι ℂ (hLoopExt Φ hΦ hΦs (-1)) •
            whittakerGen (affineSl2ExtSubalg Φ hΦ hΦs)
              (affineSl2ExtWhittakerFun Φ hΦ hΦs φ kDot)) =
        affineSl2ExtPBWBasis Φ hΦ hΦs φ kDot (α + Finsupp.single (.hIdx (-1)) 1) + err := by
  rw [← coe_affineSl2ExtComplBasis_hIdx Φ hΦ hΦs (-1)]
  exact generic_pbwMonomial_sort_append_smul_eq (affineSl2ExtSubalg Φ hΦ hΦs)
    (affineSl2ExtWhittakerFun Φ hΦ hΦs φ kDot) (isCompl_affineSl2ExtCompl_subalg Φ hΦ hΦs)
    (affineSl2ExtComplBasis Φ hΦ hΦs) (affineSl2ExtSubalgBasis Φ hΦ hΦs) (.hIdx (-1)) α

theorem not_isIrreducible_affineSl2Ext_of_whittakerVector_dSub
    (Φ : LinearMap.BilinForm ℂ Sl2) (hΦ : Φ.lieInvariant Sl2) (hΦs : Φ.IsSymm)
    (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot c : ℂ)
    (hu :
      ((2 : ℂ) • (UniversalEnvelopingAlgebra.ι ℂ (dDerivGen Φ hΦ hΦs) •
            whittakerGen (affineSl2ExtSubalg Φ hΦ hΦs)
              (affineSl2ExtWhittakerFun Φ hΦ hΦs φ kDot)) -
          c • (UniversalEnvelopingAlgebra.ι ℂ (hLoopExt Φ hΦ hΦs (-1)) •
            whittakerGen (affineSl2ExtSubalg Φ hΦ hΦs)
              (affineSl2ExtWhittakerFun Φ hΦ hΦs φ kDot))) ∈
        whittakerSpace (affineSl2ExtSubalg Φ hΦ hΦs)
          (affineSl2ExtWhittakerFun Φ hΦ hΦs φ kDot)
          (UniversalWhittakerModule (affineSl2ExtSubalg Φ hΦ hΦs)
            (affineSl2ExtWhittakerFun Φ hΦ hΦs φ kDot))) :
    ¬ LieModule.IsIrreducible ℂ (AffineSl2Ext Φ hΦ hΦs)
      (UniversalWhittakerModule (affineSl2ExtSubalg Φ hΦ hΦs)
        (affineSl2ExtWhittakerFun Φ hΦ hΦs φ kDot)) := by
  rw [← coe_affineSl2ExtComplBasis_dIdx Φ hΦ hΦs,
    ← coe_affineSl2ExtComplBasis_hIdx Φ hΦ hΦs (-1)] at hu
  exact generic_isReducible_of_dMax_sub (affineSl2ExtSubalg Φ hΦ hΦs)
    (affineSl2ExtWhittakerFun Φ hΦ hΦs φ kDot) (isCompl_affineSl2ExtCompl_subalg Φ hΦ hΦs)
    (affineSl2ExtComplBasis Φ hΦ hΦs) (affineSl2ExtSubalgBasis Φ hΦ hΦs)
    .dIdx (.hIdx (-1)) le_dIdx (by decide) c hu

end ReducibilityEngine

/-! ### 5. Explicit Counterexamples ($\phi = 0$ and $\phi = \mathrm{expTailDual}$) -/

section Counterexamples

private lemma affineSl2ExtSubalg_induction
    (Φ : LinearMap.BilinForm ℂ Sl2) (hΦ : Φ.lieInvariant Sl2) (hΦs : Φ.IsSymm)
    (P : affineSl2ExtSubalg Φ hΦ hΦs → Prop) (h0 : P 0)
    (hk : P ⟨kCenterExt Φ hΦ hΦs, kCenterExt_mem_affineSl2ExtSubalg Φ hΦ hΦs⟩)
    (he : ∀ k : ℤ, P ⟨eLoopExt Φ hΦ hΦs k, eLoopExt_mem_affineSl2ExtSubalg Φ hΦ hΦs k⟩)
    (hadd : ∀ x y, P x → P y → P (x + y)) (hsmul : ∀ (c : ℂ) x, P x → P (c • x))
    (y : affineSl2ExtSubalg Φ hΦ hΦs) : P y := by
  rw [← (affineSl2ExtSubalgBasis Φ hΦ hΦs).linearCombination_repr y,
    Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_induction _ P hadd h0 fun i _ ↦ hsmul _ _ ?_
  cases i with
  | bot =>
    have hbot : affineSl2ExtSubalgBasis Φ hΦ hΦs ⊥ =
        ⟨kCenterExt Φ hΦ hΦs, kCenterExt_mem_affineSl2ExtSubalg Φ hΦ hΦs⟩ :=
      Subtype.ext (coe_affineSl2ExtSubalgBasis_bot Φ hΦ hΦs)
    rwa [hbot]
  | coe k =>
    have hcoe : affineSl2ExtSubalgBasis Φ hΦ hΦs (k : WithBot ℤ) =
        ⟨eLoopExt Φ hΦ hΦs k, eLoopExt_mem_affineSl2ExtSubalg Φ hΦ hΦs k⟩ :=
      Subtype.ext (coe_affineSl2ExtSubalgBasis_coe Φ hΦ hΦs k)
    rw [hcoe]; exact he k

private lemma not_isIrreducible_affineSl2Ext_of_rec
    (Φ : LinearMap.BilinForm ℂ Sl2) (hΦ : Φ.lieInvariant Sl2) (hΦs : Φ.IsSymm)
    (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot c : ℂ)
    (hrec : ∀ k : ℤ, (2 : ℂ) * ((k : ℂ) * φ (LaurentPolynomial.T k)) =
      c * ((2 : ℂ) * φ (LaurentPolynomial.T (k - 1)))) :
    ¬ LieModule.IsIrreducible ℂ (AffineSl2Ext Φ hΦ hΦs)
      (UniversalWhittakerModule (affineSl2ExtSubalg Φ hΦ hΦs)
        (affineSl2ExtWhittakerFun Φ hΦ hΦs φ kDot)) := by
  refine not_isIrreducible_affineSl2Ext_of_whittakerVector_dSub Φ hΦ hΦs φ kDot c ?_
  intro y
  induction y using affineSl2ExtSubalg_induction Φ hΦ hΦs with
  | h0 =>
    exact generic_whittaker_hzero (affineSl2ExtSubalg Φ hΦ hΦs)
      (affineSl2ExtWhittakerFun Φ hΦ hΦs φ kDot) _
  | hk =>
    rw [affineSl2ExtWhittakerFun_apply_kCenterExt Φ hΦ hΦs φ kDot]
    exact generic_whittaker_step_sub
      (generic_bracket_iota_smul_eq_sub (affineSl2ExtSubalg Φ hΦ hΦs)
        (affineSl2ExtWhittakerFun Φ hΦ hΦs φ kDot)
        ⟨kCenterExt Φ hΦ hΦs, kCenterExt_mem_affineSl2ExtSubalg Φ hΦ hΦs⟩
        (dDerivGen Φ hΦ hΦs) kDot 0
        ⟨kCenterExt Φ hΦ hΦs, kCenterExt_mem_affineSl2ExtSubalg Φ hΦ hΦs⟩
        (by rw [lie_kCenterExt_left, neg_zero, zero_smul])
        (affineSl2ExtWhittakerFun_apply_kCenterExt Φ hΦ hΦs φ kDot))
      (generic_bracket_iota_smul_eq_sub (affineSl2ExtSubalg Φ hΦ hΦs)
        (affineSl2ExtWhittakerFun Φ hΦ hΦs φ kDot)
        ⟨kCenterExt Φ hΦ hΦs, kCenterExt_mem_affineSl2ExtSubalg Φ hΦ hΦs⟩
        (hLoopExt Φ hΦ hΦs (-1)) kDot 0
        ⟨kCenterExt Φ hΦ hΦs, kCenterExt_mem_affineSl2ExtSubalg Φ hΦ hΦs⟩
        (by rw [lie_kCenterExt_left, neg_zero, zero_smul])
        (affineSl2ExtWhittakerFun_apply_kCenterExt Φ hΦ hΦs φ kDot)) (by ring)
  | he k =>
    rw [affineSl2ExtWhittakerFun_apply_eLoopExt Φ hΦ hΦs φ kDot k]
    refine generic_whittaker_step_sub
      (generic_bracket_iota_smul_eq_sub (affineSl2ExtSubalg Φ hΦ hΦs)
        (affineSl2ExtWhittakerFun Φ hΦ hΦs φ kDot)
        ⟨eLoopExt Φ hΦ hΦs k, eLoopExt_mem_affineSl2ExtSubalg Φ hΦ hΦs k⟩
        (dDerivGen Φ hΦ hΦs) (φ (LaurentPolynomial.T k)) (k : ℂ)
        ⟨eLoopExt Φ hΦ hΦs k, eLoopExt_mem_affineSl2ExtSubalg Φ hΦ hΦs k⟩
        (lie_eLoopExt_dDerivGen Φ hΦ hΦs k)
        (affineSl2ExtWhittakerFun_apply_eLoopExt Φ hΦ hΦs φ kDot k))
      (generic_bracket_iota_smul_eq_sub (affineSl2ExtSubalg Φ hΦ hΦs)
        (affineSl2ExtWhittakerFun Φ hΦ hΦs φ kDot)
        ⟨eLoopExt Φ hΦ hΦs k, eLoopExt_mem_affineSl2ExtSubalg Φ hΦ hΦs k⟩
        (hLoopExt Φ hΦ hΦs (-1)) (φ (LaurentPolynomial.T k)) 2
        ⟨eLoopExt Φ hΦ hΦs (k + -1), eLoopExt_mem_affineSl2ExtSubalg Φ hΦ hΦs (k + -1)⟩
        (lie_eLoopExt_hLoopExt Φ hΦ hΦs k (-1))
        (affineSl2ExtWhittakerFun_apply_eLoopExt Φ hΦ hΦs φ kDot k)) ?_
    simp only [affineSl2ExtWhittakerFun_apply_eLoopExt]; rw [← sub_eq_add_neg]; exact hrec k
  | hadd _ _ ih₁ ih₂ =>
    exact generic_whittaker_hadd (affineSl2ExtSubalg Φ hΦ hΦs)
      (affineSl2ExtWhittakerFun Φ hΦ hΦs φ kDot) ih₁ ih₂
  | hsmul r _ ih =>
    exact generic_whittaker_hsmul (affineSl2ExtSubalg Φ hΦ hΦs)
      (affineSl2ExtWhittakerFun Φ hΦ hΦs φ kDot) r ih

/-- **Counterexample 1 to Remark 5.10** (at $\phi = 0 \in \mathcal{E}$): for any invariant
symmetric bilinear form $\Phi$ on $\mathfrak{sl}_2(\mathbb{C})$ and any $\dot{k} \in \mathbb{C}$,
the universal Whittaker module $W(\widetilde{\mathfrak{sl}_2}, 0, \dot{k})$ is reducible. -/
theorem not_isIrreducible_affineSl2Ext_at_zero
    (Φ : LinearMap.BilinForm ℂ Sl2) (hΦ : Φ.lieInvariant Sl2) (hΦs : Φ.IsSymm) (kDot : ℂ) :
    ¬ LieModule.IsIrreducible ℂ (AffineSl2Ext Φ hΦ hΦs)
      (UniversalWhittakerModule (affineSl2ExtSubalg Φ hΦ hΦs)
        (affineSl2ExtWhittakerFun Φ hΦ hΦs 0 kDot)) :=
  not_isIrreducible_affineSl2Ext_of_rec Φ hΦ hΦs 0 kDot 0 fun _ ↦ by simp

/-- The dual functional $\phi \in \mathcal{A}^*$ sending $t^n \mapsto (n!)^{-1}$ for $n \ge 0$
and $t^n \mapsto 0$ for $n < 0$. -/
@[expose] noncomputable def expTailDual : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ :=
  (AddMonoidAlgebra.basis ℤ ℂ).constr ℂ fun n : ℤ ↦
    if 0 ≤ n then ((n.toNat.factorial : ℂ)⁻¹) else 0

theorem expTailDual_def :
    expTailDual = (AddMonoidAlgebra.basis ℤ ℂ).constr ℂ fun n : ℤ ↦
      if 0 ≤ n then ((n.toNat.factorial : ℂ)⁻¹) else 0 := rfl

@[simp] theorem expTailDual_T (n : ℤ) :
    expTailDual (LaurentPolynomial.T n) = if 0 ≤ n then ((n.toNat.factorial : ℂ)⁻¹) else 0 :=
  Module.Basis.constr_basis (AddMonoidAlgebra.basis ℤ ℂ) ℂ _ n

/-- Recurrence $k \, \mathrm{expTailDual}(t^k) = \mathrm{expTailDual}(t^{k-1})$ for all
$k \in \mathbb{Z}$. -/
theorem mul_expTailDual_T (k : ℤ) :
    (k : ℂ) * expTailDual (LaurentPolynomial.T k) = expTailDual (LaurentPolynomial.T (k - 1)) := by
  rw [expTailDual_T, expTailDual_T]
  by_cases hk : 0 < k
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k - 1)
    have hk_eq : k = ((m + 1 : ℕ) : ℤ) := by omega
    have hk0 : 0 ≤ k := by omega
    have hk1 : 0 ≤ k - 1 := by omega
    simp only [hk0, hk1, ↓reduceIte]
    have ht1 : k.toNat = m + 1 := by omega
    have ht2 : (k - 1).toNat = m := by omega
    rw [ht1, ht2, hk_eq, Nat.factorial_succ]
    push_cast; field_simp [show ((m : ℂ) + 1) ≠ 0 by exact_mod_cast Nat.succ_ne_zero m]
  · have hkm1 : ¬ 0 ≤ k - 1 := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkm1]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega : ¬ 0 ≤ k), mul_zero]

private lemma laurentAct_toLaurent_poly_T (P : Polynomial ℂ) (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (n : ℤ) :
    laurentAct (Polynomial.toLaurent P) φ (LaurentPolynomial.T n) =
      ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * φ (LaurentPolynomial.T (n + (j : ℤ))) := by
  have hP : Polynomial.toLaurent P =
      ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j • LaurentPolynomial.T (j : ℤ) := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
    rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.toLaurent_C_mul_T,
      LaurentPolynomial.C_eq_algebraMap, Algebra.smul_def]
  rw [hP]
  induction Finset.range (P.natDegree + 1) using Finset.induction_on with
  | empty => simp
  | insert j s hj ihs =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, laurentAct_add, LinearMap.add_apply,
      laurentAct_smul, LinearMap.smul_apply, laurentAct_T_apply_T, smul_eq_mul, ihs]

/-- The functional `expTailDual` does not lie in the exp-polynomial subspace $\mathcal{E}$. -/
theorem expTailDual_notMem_expPolySubmodule : expTailDual ∉ expPolySubmodule := by
  intro hmem; obtain ⟨P, hdeg, hP⟩ := exists_poly_mem_laurentAnn hmem
  have hP0 : P ≠ 0 := fun h ↦ by simp [h] at hdeg
  have hev : laurentAct (Polynomial.toLaurent P) expTailDual
      (LaurentPolynomial.T (-(P.natDegree : ℤ))) = 0 := by
    rw [mem_laurentAnn_iff.mp hP, LinearMap.zero_apply]
  rw [laurentAct_toLaurent_poly_T, Finset.sum_eq_single P.natDegree] at hev
  · simp only [neg_add_cancel, expTailDual_T, le_refl, ↓reduceIte, Int.toNat_zero,
      Nat.factorial_zero, Nat.cast_one, inv_one, mul_one] at hev
    exact Polynomial.leadingCoeff_ne_zero.mpr hP0 hev
  · intro j hj _
    have hj_lt : j < P.natDegree := by have := Finset.mem_range.mp hj; omega
    have hneg : ¬ 0 ≤ -(P.natDegree : ℤ) + (j : ℤ) := by omega
    rw [expTailDual_T, ite_eq_right_iff.mpr fun h ↦ absurd h hneg, mul_zero]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self P.natDegree)) hnot

/-- **Counterexample 2 to Remark 5.10** (at `expTailDual` $\notin \mathcal{E}$): for any invariant
symmetric bilinear form $\Phi$ on $\mathfrak{sl}_2(\mathbb{C})$ and any $\dot{k} \in \mathbb{C}$,
the universal Whittaker module $W(\widetilde{\mathfrak{sl}_2}, \mathrm{expTailDual}, \dot{k})$ is
also reducible. -/
theorem not_isIrreducible_affineSl2Ext_at_expTailDual
    (Φ : LinearMap.BilinForm ℂ Sl2) (hΦ : Φ.lieInvariant Sl2) (hΦs : Φ.IsSymm) (kDot : ℂ) :
    ¬ LieModule.IsIrreducible ℂ (AffineSl2Ext Φ hΦ hΦs)
      (UniversalWhittakerModule (affineSl2ExtSubalg Φ hΦ hΦs)
        (affineSl2ExtWhittakerFun Φ hΦ hΦs expTailDual kDot)) :=
  not_isIrreducible_affineSl2Ext_of_rec Φ hΦ hΦs expTailDual kDot 1 fun k ↦ by
    rw [mul_expTailDual_T k, one_mul]

end Counterexamples

/-! ### 6. Public Refutations of Remark 5.10 and Non-Vacuity Witness -/

private lemma isIrreducible_affineSl2Ext_of_isSimpleModule
    (Φ : LinearMap.BilinForm ℂ Sl2) (hΦ : Φ.lieInvariant Sl2) (hΦs : Φ.IsSymm)
    (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ)
    (hsimp :
      let _ : Module (UniversalEnvelopingAlgebra ℂ (AffineSl2Ext Φ hΦ hΦs))
          (UniversalWhittakerModule (affineSl2ExtSubalg Φ hΦ hΦs)
            (affineSl2ExtWhittakerFun Φ hΦ hΦs φ kDot)) :=
        TauCeti.UniversalEnvelopingAlgebra.asModule ℂ _ _;
      IsSimpleModule (UniversalEnvelopingAlgebra ℂ (AffineSl2Ext Φ hΦ hΦs))
        (UniversalWhittakerModule (affineSl2ExtSubalg Φ hΦ hΦs)
          (affineSl2ExtWhittakerFun Φ hΦ hΦs φ kDot))) :
    LieModule.IsIrreducible ℂ (AffineSl2Ext Φ hΦ hΦs)
      (UniversalWhittakerModule (affineSl2ExtSubalg Φ hΦ hΦs)
        (affineSl2ExtWhittakerFun Φ hΦ hΦs φ kDot)) := by
  let L := AffineSl2Ext Φ hΦ hΦs
  let V := UniversalWhittakerModule (affineSl2ExtSubalg Φ hΦ hΦs)
    (affineSl2ExtWhittakerFun Φ hΦ hΦs φ kDot)
  exact (@TauCeti.UniversalEnvelopingAlgebra.isIrreducible_iff_isSimpleModule ℂ L V
    _ _ _ _ _ (TauCeti.UniversalEnvelopingAlgebra.asModule ℂ L V)
    (TauCeti.UniversalEnvelopingAlgebra.isScalarTower_asModule ℂ L V) _
    (TauCeti.UniversalEnvelopingAlgebra.asModule_ι_smul ℂ L V)).mpr hsimp

/-- **Refutation of the literal statement of Remark 5.10**
(`Whittaker-mod-Li-Tan-Wang.tex:1255`, `arXiv:2509.24574v1`): under all standing hypotheses
(a nondegenerate invariant symmetric bilinear form on $\mathfrak{sl}_2(\mathbb{C})$ and arbitrary
$\phi \in \mathcal{A}^*$, $\dot{k} \in \mathbb{C}$), the equivalence
$W(\widetilde{\mathfrak{sl}_2}, \phi, \dot{k})$ simple $\iff \phi \in \mathcal{E}$ fails at
`sl2TraceForm`, $\phi = 0 \in \mathcal{E}$, $\dot{k} = 0$. -/
theorem not_remark_affineSl2Ext_literal :
    ¬ (∀ (Φ : LinearMap.BilinForm ℂ Sl2) (hΦ : Φ.lieInvariant Sl2) (hΦs : Φ.IsSymm),
      (∀ x : Sl2, (∀ y : Sl2, Φ x y = 0) → x = 0) →
      ∀ (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ),
        LieModule.IsIrreducible ℂ (AffineSl2Ext Φ hΦ hΦs)
          (UniversalWhittakerModule (affineSl2ExtSubalg Φ hΦ hΦs)
            (affineSl2ExtWhittakerFun Φ hΦ hΦs φ kDot)) ↔
          φ ∈ expPolySubmodule) := fun hlit ↦
  not_isIrreducible_affineSl2Ext_at_zero sl2TraceForm sl2TraceForm_lieInvariant
    sl2TraceForm_isSymm 0 ((hlit sl2TraceForm sl2TraceForm_lieInvariant sl2TraceForm_isSymm
      sl2TraceForm_nondegenerate 0 0).mpr expPolySubmodule.zero_mem)

/-- **Refutation of the literal statement of Remark 5.10
($\mathrm{U}(\widetilde{\mathfrak{sl}_2})$-module version)**
(`Whittaker-mod-Li-Tan-Wang.tex:1255`, `arXiv:2509.24574v1`). -/
theorem not_remark_affineSl2Ext_literal_isSimpleModule :
    ¬ (∀ (Φ : LinearMap.BilinForm ℂ Sl2) (hΦ : Φ.lieInvariant Sl2) (hΦs : Φ.IsSymm),
      (∀ x : Sl2, (∀ y : Sl2, Φ x y = 0) → x = 0) →
      ∀ (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ),
        (let _ : Module (UniversalEnvelopingAlgebra ℂ (AffineSl2Ext Φ hΦ hΦs))
            (UniversalWhittakerModule (affineSl2ExtSubalg Φ hΦ hΦs)
              (affineSl2ExtWhittakerFun Φ hΦ hΦs φ kDot)) :=
          TauCeti.UniversalEnvelopingAlgebra.asModule ℂ _ _;
         IsSimpleModule (UniversalEnvelopingAlgebra ℂ (AffineSl2Ext Φ hΦ hΦs))
           (UniversalWhittakerModule (affineSl2ExtSubalg Φ hΦ hΦs)
             (affineSl2ExtWhittakerFun Φ hΦ hΦs φ kDot))) ↔
          φ ∈ expPolySubmodule) := fun hlit ↦
  not_isIrreducible_affineSl2Ext_at_zero sl2TraceForm sl2TraceForm_lieInvariant
    sl2TraceForm_isSymm 0 (isIrreducible_affineSl2Ext_of_isSimpleModule sl2TraceForm
      sl2TraceForm_lieInvariant sl2TraceForm_isSymm 0 0 ((hlit sl2TraceForm
        sl2TraceForm_lieInvariant sl2TraceForm_isSymm sl2TraceForm_nondegenerate 0 0).mpr
          expPolySubmodule.zero_mem))

/-- **Refutation of the flipped statement of Remark 5.10**
(`Whittaker-mod-Li-Tan-Wang.tex:1255`, `arXiv:2509.24574v1`): under all standing hypotheses,
the flipped equivalence $W(\widetilde{\mathfrak{sl}_2}, \phi, \dot{k})$ simple $\iff \phi \notin
\mathcal{E}$ also fails at `sl2TraceForm`, $\phi = \mathrm{expTailDual} \notin \mathcal{E}$,
$\dot{k} = 0$. -/
theorem not_remark_affineSl2Ext_flipped :
    ¬ (∀ (Φ : LinearMap.BilinForm ℂ Sl2) (hΦ : Φ.lieInvariant Sl2) (hΦs : Φ.IsSymm),
      (∀ x : Sl2, (∀ y : Sl2, Φ x y = 0) → x = 0) →
      ∀ (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ),
        LieModule.IsIrreducible ℂ (AffineSl2Ext Φ hΦ hΦs)
          (UniversalWhittakerModule (affineSl2ExtSubalg Φ hΦ hΦs)
            (affineSl2ExtWhittakerFun Φ hΦ hΦs φ kDot)) ↔
          φ ∉ expPolySubmodule) := fun hflip ↦
  not_isIrreducible_affineSl2Ext_at_expTailDual sl2TraceForm sl2TraceForm_lieInvariant
    sl2TraceForm_isSymm 0 ((hflip sl2TraceForm sl2TraceForm_lieInvariant sl2TraceForm_isSymm
      sl2TraceForm_nondegenerate expTailDual 0).mpr expTailDual_notMem_expPolySubmodule)

/-- **Refutation of the flipped statement of Remark 5.10
($\mathrm{U}(\widetilde{\mathfrak{sl}_2})$-module version)**
(`Whittaker-mod-Li-Tan-Wang.tex:1255`, `arXiv:2509.24574v1`). -/
theorem not_remark_affineSl2Ext_flipped_isSimpleModule :
    ¬ (∀ (Φ : LinearMap.BilinForm ℂ Sl2) (hΦ : Φ.lieInvariant Sl2) (hΦs : Φ.IsSymm),
      (∀ x : Sl2, (∀ y : Sl2, Φ x y = 0) → x = 0) →
      ∀ (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ),
        (let _ : Module (UniversalEnvelopingAlgebra ℂ (AffineSl2Ext Φ hΦ hΦs))
            (UniversalWhittakerModule (affineSl2ExtSubalg Φ hΦ hΦs)
              (affineSl2ExtWhittakerFun Φ hΦ hΦs φ kDot)) :=
          TauCeti.UniversalEnvelopingAlgebra.asModule ℂ _ _;
         IsSimpleModule (UniversalEnvelopingAlgebra ℂ (AffineSl2Ext Φ hΦ hΦs))
           (UniversalWhittakerModule (affineSl2ExtSubalg Φ hΦ hΦs)
             (affineSl2ExtWhittakerFun Φ hΦ hΦs φ kDot))) ↔
          φ ∉ expPolySubmodule) := fun hflip ↦
  not_isIrreducible_affineSl2Ext_at_expTailDual sl2TraceForm sl2TraceForm_lieInvariant
    sl2TraceForm_isSymm 0 (isIrreducible_affineSl2Ext_of_isSimpleModule sl2TraceForm
      sl2TraceForm_lieInvariant sl2TraceForm_isSymm expTailDual 0 ((hflip sl2TraceForm
        sl2TraceForm_lieInvariant sl2TraceForm_isSymm sl2TraceForm_nondegenerate expTailDual 0).mpr
          expTailDual_notMem_expPolySubmodule))

/-- **Non-vacuity witness for Remark 5.10**: the standing hypotheses on
$\widetilde{\mathfrak{sl}_2}$ are jointly satisfied on `sl2TraceForm`, and both $\phi = 0 \in
\mathcal{E}$ and $\phi = \mathrm{expTailDual} \notin \mathcal{E}$ yield reducible universal
Whittaker modules $W(\widetilde{\mathfrak{sl}_2}, \phi, \dot{k})$. -/
theorem nonvacuity_affineSl2Ext :
    ∃ (Φ : LinearMap.BilinForm ℂ Sl2) (hΦ : Φ.lieInvariant Sl2) (hΦs : Φ.IsSymm),
      (∀ x : Sl2, (∀ y : Sl2, Φ x y = 0) → x = 0) ∧
      IsWhittakerPair (AffineSl2Ext Φ hΦ hΦs) (affineSl2ExtSubalg Φ hΦ hΦs) ∧
      (∃ φ ∈ expPolySubmodule, ∃ kDot : ℂ,
        ¬ LieModule.IsIrreducible ℂ (AffineSl2Ext Φ hΦ hΦs)
          (UniversalWhittakerModule (affineSl2ExtSubalg Φ hΦ hΦs)
            (affineSl2ExtWhittakerFun Φ hΦ hΦs φ kDot))) ∧
      (∃ φ ∉ expPolySubmodule, ∃ kDot : ℂ,
        ¬ LieModule.IsIrreducible ℂ (AffineSl2Ext Φ hΦ hΦs)
          (UniversalWhittakerModule (affineSl2ExtSubalg Φ hΦ hΦs)
            (affineSl2ExtWhittakerFun Φ hΦ hΦs φ kDot))) :=
  ⟨sl2TraceForm, sl2TraceForm_lieInvariant, sl2TraceForm_isSymm,
    sl2TraceForm_nondegenerate,
    affineSl2ExtWhittakerPair sl2TraceForm sl2TraceForm_lieInvariant sl2TraceForm_isSymm,
    ⟨0, expPolySubmodule.zero_mem, 0,
      not_isIrreducible_affineSl2Ext_at_zero sl2TraceForm sl2TraceForm_lieInvariant
        sl2TraceForm_isSymm 0⟩,
    ⟨expTailDual, expTailDual_notMem_expPolySubmodule, 0,
      not_isIrreducible_affineSl2Ext_at_expTailDual sl2TraceForm sl2TraceForm_lieInvariant
        sl2TraceForm_isSymm 0⟩⟩

end Papers.arxiv_2509_24574
