module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Callum Barber, Nik Ruškuc, "Semigroup
   Congruences and Subsemigroups of the Direct Square", arXiv:2504.02428v1,
   https://arxiv.org/abs/2504.02428v1, DOI: https://doi.org/10.1017/S0004972725100166. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.Bicyclic
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Papers.arxiv_2504_02428.CompletelySimple

/-!
# Quotients, Bruck–Reilly Extensions, and Generalized Baer–Levi Semigroups

This module formalizes Section 3 (*Some Further Infinite Non-DSC Semigroups*) of Callum Barber and
Nik Ruškuc, *Semigroup Congruences and Subsemigroups of the Direct Square* (`arXiv:2504.02428`):

- **Theorem 3.1 (`\label{quotient}`, lines 413–429)**: If $S$ is a DSC semigroup and $\sigma$ is a
  congruence on $S$, then $S/\sigma$ is DSC (`IsDSC.quotient`), and more generally every
  homomorphic image of a DSC semigroup is DSC (`IsDSC.of_surjective`).
- **Bruck–Reilly extensions (lines 402–406) & Theorem 3.2 (`\label{bruck-reilly}`, lines 433–445)**:
  The Bruck–Reilly extension `BruckReilly S θ` of a semigroup $S$ with respect to an endomorphism
  $\theta : S \to_{\mathrm{sg}} S$ maps surjectively onto `Semigroup.BicyclicMonoid` (when $S$ is
  nonempty). Since `Semigroup.BicyclicMonoid` is an inverse semigroup that is not a group, it is
  not DSC (`not_isDSC_bicyclicMonoid`), and hence `BruckReilly S θ` is not DSC
  (`not_isDSC_bruckReilly`).
- **Generalized Baer–Levi semigroups (lines 447–455) & Theorem 3.3 (`\label{Baer Levi}`,
  lines 457–476)**: For any infinite cardinals $p \ge q$ and set $X$ of cardinality $p$, the
  generalized Baer–Levi semigroup `BaerLevi X q hq` (and `BaerLeviCard p q hq`) is idempotent-free
  (`baerLevi_not_isIdempotentElem`) and not DSC (`not_isDSC_baerLevi`, `not_isDSC_baerLeviCard`),
  witnessed by the non-transitive symmetric diagonal subsemigroup
  $\rho = \{(f, g) : (X \setminus Xf) \cap (X \setminus Xg) \neq \emptyset\}$ (`baerLeviRho`).
-/

public section

namespace Papers.arxiv_2504_02428

open Semigroup Cardinal

/-! ### 1. Theorem 3.1: Quotients and Homomorphic Images of DSC Semigroups -/

section QuotientDSC

/-- **Theorem 3.1 (`\label{quotient}`, lines 413–429)**: Let $S$ be a DSC semigroup and let
$\sigma$ be a congruence on $S$. Then the quotient $S / \sigma$ is also DSC. -/
theorem IsDSC.quotient {S : Type*} [Semigroup S] (hS : IsDSC S) (σ : Con S) :
    IsDSC σ.Quotient := by
  rw [isDSC_iff]
  intro ρ hdiag
  have hdiag' := isDiagonalSubsemigroup_iff.mp hdiag
  let ρ' : Subsemigroup (S × S) :=
    { carrier := {p : S × S | ((p.1 : σ.Quotient), (p.2 : σ.Quotient)) ∈ ρ}
      mul_mem' := fun {p q} hp hq ↦ by
        change ((((p.1 * q.1 : S) : σ.Quotient)), (((p.2 * q.2 : S) : σ.Quotient))) ∈ ρ
        rw [σ.coe_mul, σ.coe_mul]
        exact ρ.mul_mem hp hq }
  have hdiag_ρ' : IsDiagonalSubsemigroup ρ' :=
    isDiagonalSubsemigroup_iff.mpr fun x ↦ hdiag' (x : σ.Quotient)
  have hcon' := isDSC_iff.mp hS ρ' hdiag_ρ'
  rw [isCongruenceSubsemigroup_iff, isSymmetricSubsemigroup_iff, isTransitiveSubsemigroup_iff]
  refine ⟨hdiag, fun x y hxy ↦ ?_, fun x y z hxy hyz ↦ ?_⟩
  · induction x using Con.induction_on with | H a =>
    induction y using Con.induction_on with | H b =>
    exact hcon'.symm hxy
  · induction x using Con.induction_on with | H a =>
    induction y using Con.induction_on with | H b =>
    induction z using Con.induction_on with | H c =>
    exact hcon'.trans hxy hyz

/-- **Homomorphic-image corollary of Theorem 3.1 (line 431)**: Any homomorphic image of a DSC
semigroup is DSC. -/
theorem IsDSC.of_surjective {S T : Type*} [Semigroup S] [Semigroup T] (hS : IsDSC S)
    (f : S →ₙ* T) (hf : Function.Surjective f) : IsDSC T := by
  let σ : Con S := Con.ker f
  let e : σ.Quotient ≃* T :=
    { toFun := Quotient.lift f (fun _ _ h ↦ h)
      invFun := fun t ↦ ((hf t).choose : σ.Quotient)
      left_inv := fun q ↦ by
        induction q using Con.induction_on with | H s =>
        exact (Con.eq σ).mpr (hf (f s)).choose_spec
      right_inv := fun t ↦ (hf t).choose_spec
      map_mul' := fun x y ↦ by
        induction x using Con.induction_on with | H a =>
        induction y using Con.induction_on with | H b =>
        exact map_mul f a b }
  exact (isDSC_iff_of_mulEquiv e).mp (hS.quotient σ)

end QuotientDSC

/-! ### 2. Bruck–Reilly Extensions and Theorem 3.2 -/

section BruckReillyDSC

/-- Iterated composition $\theta^n : S \to_{\mathrm{sg}} S$ of a semigroup endomorphism $\theta$,
with $\theta^0 = \mathrm{id}_S$. -/
def iterMulHom {S : Type*} [Semigroup S] (θ : S →ₙ* S) : ℕ → S →ₙ* S
  | 0 => MulHom.id S
  | n + 1 => θ.comp (iterMulHom θ n)

@[simp] theorem iterMulHom_zero {S : Type*} [Semigroup S] (θ : S →ₙ* S) (s : S) :
    iterMulHom θ 0 s = s := by rfl

@[simp] theorem iterMulHom_succ {S : Type*} [Semigroup S] (θ : S →ₙ* S) (n : ℕ) (s : S) :
    iterMulHom θ (n + 1) s = θ (iterMulHom θ n s) := by rfl

theorem iterMulHom_add {S : Type*} [Semigroup S] (θ : S →ₙ* S) (m n : ℕ) (s : S) :
    iterMulHom θ (m + n) s = iterMulHom θ m (iterMulHom θ n s) := by
  induction m with
  | zero => simp
  | succ m ih => simp [Nat.succ_add, ih]

/-- **Bruck–Reilly extension $\mathsf{BR}(S, \theta)$ (lines 402–406)**: Underlying set
$\mathbb{N}_0 \times S \times \mathbb{N}_0$ equipped with the Bruck–Reilly multiplication
$(m, s, n)(p, t, q) = (m + (k - n),\; \theta^{k - n}(s)\,\theta^{k - p}(t),\; q + (k - p))$
where $k = \max(n, p)$. -/
@[ext]
structure BruckReilly (S : Type*) [Semigroup S] (θ : S →ₙ* S) where
  /-- The first natural-number coordinate $m \in \mathbb{N}_0$. -/
  left : ℕ
  /-- The semigroup coordinate $s \in S$. -/
  val : S
  /-- The second natural-number coordinate $n \in \mathbb{N}_0$. -/
  right : ℕ

private lemma bruckReilly_assoc_left (m n p q u : ℕ) :
    m + (max n p - n) + (max (q + (max n p - p)) u - (q + (max n p - p))) =
      m + (max n (p + (max q u - q)) - n) := by omega

private lemma bruckReilly_assoc_right (n p q u v : ℕ) :
    v + (max (q + (max n p - p)) u - u) =
      v + (max q u - u) + (max n (p + (max q u - q)) - (p + (max q u - q))) := by omega

private lemma bruckReilly_assoc_exp₁ (n p q u : ℕ) :
    (max (q + (max n p - p)) u - (q + (max n p - p))) + (max n p - n) =
      max n (p + (max q u - q)) - n := by omega

private lemma bruckReilly_assoc_exp₂ (n p q u : ℕ) :
    (max (q + (max n p - p)) u - (q + (max n p - p))) + (max n p - p) =
      (max n (p + (max q u - q)) - (p + (max q u - q))) + (max q u - q) := by omega

private lemma bruckReilly_assoc_exp₃ (n p q u : ℕ) :
    max (q + (max n p - p)) u - u =
      (max n (p + (max q u - q)) - (p + (max q u - q))) + (max q u - u) := by omega

instance instSemigroupBruckReilly (S : Type*) [Semigroup S] (θ : S →ₙ* S) :
    Semigroup (BruckReilly S θ) where
  mul x y :=
    let k := max x.right y.left
    ⟨x.left + (k - x.right),
     iterMulHom θ (k - x.right) x.val * iterMulHom θ (k - y.left) y.val,
     y.right + (k - y.left)⟩
  mul_assoc x y z := by
    rcases x with ⟨m, s, n⟩
    rcases y with ⟨p, t, q⟩
    rcases z with ⟨u, w, v⟩
    apply BruckReilly.ext
    · exact bruckReilly_assoc_left m n p q u
    · change
        iterMulHom θ (max (q + (max n p - p)) u - (q + (max n p - p)))
          (iterMulHom θ (max n p - n) s * iterMulHom θ (max n p - p) t) *
        iterMulHom θ (max (q + (max n p - p)) u - u) w =
        iterMulHom θ (max n (p + (max q u - q)) - n) s *
        iterMulHom θ (max n (p + (max q u - q)) - (p + (max q u - q)))
          (iterMulHom θ (max q u - q) t * iterMulHom θ (max q u - u) w)
      rw [map_mul, map_mul, ← iterMulHom_add, ← iterMulHom_add, ← iterMulHom_add,
        ← iterMulHom_add, mul_assoc,
        bruckReilly_assoc_exp₁ n p q u,
        bruckReilly_assoc_exp₂ n p q u,
        bruckReilly_assoc_exp₃ n p q u]
    · exact bruckReilly_assoc_right n p q u v

@[simp] theorem BruckReilly.mul_mk {S : Type*} [Semigroup S] {θ : S →ₙ* S}
    (m : ℕ) (s : S) (n p : ℕ) (t : S) (q : ℕ) :
    (⟨m, s, n⟩ : BruckReilly S θ) * ⟨p, t, q⟩ =
      ⟨m + (max n p - n),
       iterMulHom θ (max n p - n) s * iterMulHom θ (max n p - p) t,
       q + (max n p - p)⟩ := by rfl

/-- Projection homomorphism $\mathsf{BR}(S, \theta) \to B$ onto the bicyclic monoid (line 441). -/
def bruckReillyToBicyclic (S : Type*) [Semigroup S] (θ : S →ₙ* S) :
    BruckReilly S θ →ₙ* BicyclicMonoid where
  toFun x := ⟨x.left, x.right⟩
  map_mul' x y := by
    rcases x with ⟨m, s, n⟩
    rcases y with ⟨p, t, q⟩
    rw [BruckReilly.mul_mk, BicyclicMonoid.mul_mk_eq_max]
    apply BicyclicMonoid.ext <;> dsimp only <;> omega

@[simp] theorem bruckReillyToBicyclic_apply {S : Type*} [Semigroup S] {θ : S →ₙ* S}
    (x : BruckReilly S θ) :
    bruckReillyToBicyclic S θ x = ⟨x.left, x.right⟩ := by rfl

/-- When $S$ is nonempty, the projection $\mathsf{BR}(S, \theta) \to B$ is surjective (line 441). -/
theorem bruckReillyToBicyclic_surjective {S : Type*} [Semigroup S] [Nonempty S] (θ : S →ₙ* S) :
    Function.Surjective (bruckReillyToBicyclic S θ) := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  rintro ⟨m, n⟩
  exact ⟨⟨m, s₀, n⟩, rfl⟩

/-- The bicyclic monoid $B$ is not a group (line 442). -/
theorem not_isGroupSemigroup_bicyclicMonoid : ¬ IsGroupSemigroup BicyclicMonoid := by
  intro hG
  obtain ⟨e, hid, hinv⟩ := isGroupSemigroup_iff_exists_identity_and_inv.mp hG
  have he1 : e = 1 := by
    have h1 := (hid 1).2
    rwa [one_mul] at h1
  obtain ⟨h, hph, hhp⟩ := hinv BicyclicMonoid.p
  rw [he1] at hph hhp
  have hhq : h = BicyclicMonoid.q := by
    calc h = h * 1 := (mul_one h).symm
      _ = h * (BicyclicMonoid.p * BicyclicMonoid.q) := by rw [BicyclicMonoid.p_mul_q]
      _ = (h * BicyclicMonoid.p) * BicyclicMonoid.q := (mul_assoc _ _ _).symm
      _ = BicyclicMonoid.q := by rw [hhp, one_mul]
  rw [hhq] at hhp
  exact BicyclicMonoid.q_mul_p_ne_one hhp

/-- The bicyclic monoid $B$ is not DSC (line 443, via Theorem 2.6). -/
theorem not_isDSC_bicyclicMonoid : ¬ IsDSC BicyclicMonoid :=
  fun hDSC ↦ not_isGroupSemigroup_bicyclicMonoid hDSC.isGroupSemigroup_of_inverseSemigroup

/-- **Theorem 3.2 (`\label{bruck-reilly}`, lines 433–445)**: For any nonempty semigroup $S$ and
endomorphism $\theta$ of $S$, the Bruck–Reilly extension $\mathsf{BR}(S, \theta)$ is not DSC. -/
theorem not_isDSC_bruckReilly {S : Type*} [Semigroup S] [Nonempty S] (θ : S →ₙ* S) :
    ¬ IsDSC (BruckReilly S θ) :=
  fun hDSC ↦ not_isDSC_bicyclicMonoid
    (hDSC.of_surjective (bruckReillyToBicyclic S θ) (bruckReillyToBicyclic_surjective θ))

end BruckReillyDSC

/-! ### 3. Generalized Baer–Levi Semigroups and Theorem 3.3 -/

section BaerLeviDSC

universe u

/-- **Generalized Baer–Levi semigroup $B(p, q)$ (lines 447–454)**: For an infinite cardinal $q$ and
a set $X$, the semigroup of all injective maps $f : X \to X$ whose complement of the image
$X \setminus f(X)$ has cardinality $q$, under composition $(f \cdot g)(x) = g(f(x))$ (matching
the paper's right-action notation $X f$). -/
@[ext]
structure BaerLevi (X : Type u) (q : Cardinal.{u}) (hq : Cardinal.aleph0 ≤ q) where
  /-- The underlying map $f : X \to X$. -/
  toFun : X → X
  /-- Injectivity of $f$. -/
  injective : Function.Injective toFun
  /-- Cardinality of the complement of the range $|X \setminus X f| = q$. -/
  card_compl_range : Cardinal.mk ↑(Set.range toFun)ᶜ = q

private lemma baerLevi_compl_range_comp {X : Type u} {f g : X → X}
    (hg : Function.Injective g) :
    (Set.range (g ∘ f))ᶜ = (Set.range g)ᶜ ∪ g '' (Set.range f)ᶜ := by
  ext y
  simp only [Set.mem_compl_iff, Set.mem_range, Function.comp_apply, Set.mem_union, Set.mem_image]
  constructor
  · intro hy
    by_cases hgy : ∃ z, g z = y
    · obtain ⟨z, rfl⟩ := hgy
      refine Or.inr ⟨z, ?_, rfl⟩
      rintro ⟨x, rfl⟩
      exact hy ⟨x, rfl⟩
    · exact Or.inl hgy
  · rintro (hy | ⟨z, hz, rfl⟩)
    · rintro ⟨x, hx⟩
      exact hy ⟨f x, hx⟩
    · rintro ⟨x, hx⟩
      exact hz ⟨x, hg hx⟩

private lemma baerLevi_disjoint_compl_range {X : Type u} (f g : X → X) :
    Disjoint (Set.range g)ᶜ (g '' (Set.range f)ᶜ) := by
  rw [Set.disjoint_left]
  rintro y hy ⟨z, _, rfl⟩
  exact hy ⟨z, rfl⟩

theorem baerLevi_card_compl_range_comp {X : Type u} {q : Cardinal.{u}}
    (hq : Cardinal.aleph0 ≤ q) {f g : X → X} (hg : Function.Injective g)
    (hf_card : Cardinal.mk ↑(Set.range f)ᶜ = q)
    (hg_card : Cardinal.mk ↑(Set.range g)ᶜ = q) :
    Cardinal.mk ↑(Set.range (g ∘ f))ᶜ = q := by
  rw [baerLevi_compl_range_comp hg,
    Cardinal.mk_union_of_disjoint (baerLevi_disjoint_compl_range f g),
    hg_card, Cardinal.mk_image_eq hg, hf_card, Cardinal.add_eq_self hq]

instance instSemigroupBaerLevi (X : Type u) (q : Cardinal.{u}) (hq : Cardinal.aleph0 ≤ q) :
    Semigroup (BaerLevi X q hq) where
  mul f g :=
    { toFun := g.toFun ∘ f.toFun
      injective := g.injective.comp f.injective
      card_compl_range :=
        baerLevi_card_compl_range_comp hq g.injective f.card_compl_range g.card_compl_range }
  mul_assoc _ _ _ := rfl

@[simp] theorem BaerLevi.mul_toFun {X : Type u} {q : Cardinal.{u}} {hq : Cardinal.aleph0 ≤ q}
    (f g : BaerLevi X q hq) : (f * g).toFun = g.toFun ∘ f.toFun := by rfl

/-- The generalized Baer–Levi semigroup $B(p, q)$ constructed on the canonical carrier `p.out` of
cardinality $p$. -/
abbrev BaerLeviCard (p q : Cardinal.{u}) (hq : Cardinal.aleph0 ≤ q) : Type u :=
  BaerLevi p.out q hq

/-- Every generalized Baer–Levi semigroup $B(p, q)$ contains no idempotents (line 454). -/
theorem baerLevi_not_isIdempotentElem {X : Type u} {q : Cardinal.{u}} {hq : Cardinal.aleph0 ≤ q}
    (f : BaerLevi X q hq) : ¬ IsIdempotentElem f := by
  intro hf
  have hq_pos : 0 < Cardinal.mk ↑(Set.range f.toFun)ᶜ := by
    rw [f.card_compl_range]
    exact lt_of_lt_of_le Cardinal.aleph0_pos hq
  obtain ⟨⟨y, hy⟩⟩ := Cardinal.mk_ne_zero_iff.mp (ne_of_gt hq_pos)
  have hcomp : ∀ x : X, f.toFun (f.toFun x) = f.toFun x :=
    fun x ↦ congrFun (congrArg BaerLevi.toFun hf.eq) x
  have hfy : f.toFun y = y := f.injective (hcomp y)
  exact hy ⟨y, hfy⟩

/-- The relation $\rho = \{(f, g) \in B \times B : (X \setminus X f) \cap (X \setminus X g) \neq
\emptyset\}$ from the proof of Theorem 3.3 (line 465). -/
def baerLeviRho (X : Type u) (q : Cardinal.{u}) (hq : Cardinal.aleph0 ≤ q) :
    Subsemigroup (BaerLevi X q hq × BaerLevi X q hq) where
  carrier := {p | ((Set.range p.1.toFun)ᶜ ∩ (Set.range p.2.toFun)ᶜ).Nonempty}
  mul_mem' {p₁ p₂} _ hp₂ := by
    rcases hp₂ with ⟨y, hy₁, hy₂⟩
    refine ⟨y, ?_, ?_⟩
    · intro h
      rcases h with ⟨x, hx⟩
      exact hy₁ ⟨p₁.1.toFun x, hx⟩
    · intro h
      rcases h with ⟨x, hx⟩
      exact hy₂ ⟨p₁.2.toFun x, hx⟩

@[simp, grind =] theorem mem_baerLeviRho_iff {X : Type u} {q : Cardinal.{u}}
    {hq : Cardinal.aleph0 ≤ q} {f g : BaerLevi X q hq} :
    (f, g) ∈ baerLeviRho X q hq ↔
      ((Set.range f.toFun)ᶜ ∩ (Set.range g.toFun)ᶜ).Nonempty := Iff.rfl

/-- `baerLeviRho` is a diagonal subsemigroup of $B \times B$ (line 467). -/
theorem isDiagonalSubsemigroup_baerLeviRho (X : Type u) (q : Cardinal.{u})
    (hq : Cardinal.aleph0 ≤ q) : IsDiagonalSubsemigroup (baerLeviRho X q hq) := by
  rw [isDiagonalSubsemigroup_iff]
  intro f
  rw [mem_baerLeviRho_iff, Set.inter_self]
  have hpos : 0 < Cardinal.mk ↑(Set.range f.toFun)ᶜ := by
    rw [f.card_compl_range]
    exact lt_of_lt_of_le Cardinal.aleph0_pos hq
  obtain ⟨⟨y, hy⟩⟩ := Cardinal.mk_ne_zero_iff.mp (ne_of_gt hpos)
  exact ⟨y, hy⟩

/-- `baerLeviRho` is symmetric (line 467). -/
theorem isSymmetricSubsemigroup_baerLeviRho (X : Type u) (q : Cardinal.{u})
    (hq : Cardinal.aleph0 ≤ q) : IsSymmetricSubsemigroup (baerLeviRho X q hq) := by
  rw [isSymmetricSubsemigroup_iff]
  intro f g hfg
  rw [mem_baerLeviRho_iff, Set.inter_comm]
  exact mem_baerLeviRho_iff.mp hfg

private lemma exists_baerLevi_of_compl_eq {X : Type u} {q : Cardinal.{u}}
    (hq : Cardinal.aleph0 ≤ q) {C : Set X}
    (hC_card : Cardinal.mk C = q) (hcompl_card : Cardinal.mk ↑Cᶜ = Cardinal.mk X) :
    ∃ f : BaerLevi X q hq, (Set.range f.toFun)ᶜ = C := by
  obtain ⟨e⟩ := Cardinal.eq.mp hcompl_card.symm
  let toFun : X → X := fun x ↦ (e x).1
  have hinj : Function.Injective toFun := Subtype.val_injective.comp e.injective
  have hrange : Set.range toFun = Cᶜ := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact (e x).2
    · intro hy
      exact ⟨e.symm ⟨y, hy⟩, by simp [toFun]⟩
  have hcompl : (Set.range toFun)ᶜ = C := by
    rw [hrange, compl_compl]
  exact ⟨⟨toFun, hinj, by rw [hcompl, hC_card]⟩, hcompl⟩

/-- `baerLeviRho` is not transitive whenever $q \le |X|$ (lines 468–475). -/
theorem not_isTransitiveSubsemigroup_baerLeviRho {X : Type u} {q : Cardinal.{u}}
    (hq : Cardinal.aleph0 ≤ q) (hqp : q ≤ Cardinal.mk X) :
    ¬ IsTransitiveSubsemigroup (baerLeviRho X q hq) := by
  intro htrans
  have hp_inf : Cardinal.aleph0 ≤ Cardinal.mk X := le_trans hq hqp
  have hsum : Cardinal.mk (X ⊕ X) = Cardinal.mk X := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.add_eq_self hp_inf]
  obtain ⟨eSplit⟩ := Cardinal.eq.mp hsum
  let A : Set X := eSplit '' Set.range Sum.inl
  let B : Set X := eSplit '' Set.range Sum.inr
  have hAB_disj : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, ⟨x, rfl⟩, rfl⟩ ⟨b, ⟨y, rfl⟩, hEq⟩
    exact Sum.inl_ne_inr (eSplit.injective hEq.symm)
  have hA_card : Cardinal.mk A = Cardinal.mk X := by
    rw [Cardinal.mk_image_eq eSplit.injective, Cardinal.mk_range_eq _ Sum.inl_injective]
  have hB_card : Cardinal.mk B = Cardinal.mk X := by
    rw [Cardinal.mk_image_eq eSplit.injective, Cardinal.mk_range_eq _ Sum.inr_injective]
  obtain ⟨eA⟩ := Cardinal.eq.mp hA_card
  obtain ⟨eB⟩ := Cardinal.eq.mp hB_card
  obtain ⟨iQ₀⟩ := Cardinal.out_embedding.mp hqp
  obtain ⟨eX⟩ := Cardinal.eq.mp (Cardinal.mk_out (Cardinal.mk X))
  let iQ : q.out ↪ X := iQ₀.trans eX.toEmbedding
  let A' : Set X := (fun a : A ↦ a.1) '' (eA.symm '' Set.range iQ)
  let B' : Set X := (fun b : B ↦ b.1) '' (eB.symm '' Set.range iQ)
  have hA'_sub : A' ⊆ A := by
    rintro _ ⟨a, _, rfl⟩
    exact a.2
  have hB'_sub : B' ⊆ B := by
    rintro _ ⟨b, _, rfl⟩
    exact b.2
  have hA'_card : Cardinal.mk A' = q := by
    rw [Cardinal.mk_image_eq Subtype.val_injective, Cardinal.mk_image_eq eA.symm.injective,
      Cardinal.mk_range_eq _ iQ.injective, Cardinal.mk_out]
  have hB'_card : Cardinal.mk B' = q := by
    rw [Cardinal.mk_image_eq Subtype.val_injective, Cardinal.mk_image_eq eB.symm.injective,
      Cardinal.mk_range_eq _ iQ.injective, Cardinal.mk_out]
  have hA'_ne : A'.Nonempty := by
    have hpos : 0 < Cardinal.mk A' := by
      rw [hA'_card]
      exact lt_of_lt_of_le Cardinal.aleph0_pos hq
    obtain ⟨⟨x, hx⟩⟩ := Cardinal.mk_ne_zero_iff.mp (ne_of_gt hpos)
    exact ⟨x, hx⟩
  have hB'_ne : B'.Nonempty := by
    have hpos : 0 < Cardinal.mk B' := by
      rw [hB'_card]
      exact lt_of_lt_of_le Cardinal.aleph0_pos hq
    obtain ⟨⟨y, hy⟩⟩ := Cardinal.mk_ne_zero_iff.mp (ne_of_gt hpos)
    exact ⟨y, hy⟩
  obtain ⟨x, hxA'⟩ := hA'_ne
  obtain ⟨y, hyB'⟩ := hB'_ne
  have hx_not_B' : x ∉ B' := fun hxB' ↦
    Set.disjoint_left.mp hAB_disj (hA'_sub hxA') (hB'_sub hxB')
  have hA'_compl_card : Cardinal.mk ↑A'ᶜ = Cardinal.mk X := by
    apply le_antisymm (Cardinal.mk_subtype_le _)
    have hsub : B ⊆ A'ᶜ := fun z hzB hzA' ↦
      Set.disjoint_left.mp hAB_disj (hA'_sub hzA') hzB
    calc Cardinal.mk X = Cardinal.mk B := hB_card.symm
      _ ≤ Cardinal.mk ↑A'ᶜ := Cardinal.mk_le_mk_of_subset hsub
  have hB'_compl_card : Cardinal.mk ↑B'ᶜ = Cardinal.mk X := by
    apply le_antisymm (Cardinal.mk_subtype_le _)
    have hsub : A ⊆ B'ᶜ := fun z hzA hzB' ↦
      Set.disjoint_left.mp hAB_disj hzA (hB'_sub hzB')
    calc Cardinal.mk X = Cardinal.mk A := hA_card.symm
      _ ≤ Cardinal.mk ↑B'ᶜ := Cardinal.mk_le_mk_of_subset hsub
  have hB'x_card : Cardinal.mk ↑(insert x B') = q := by
    rw [Cardinal.mk_insert hx_not_B', hB'_card,
      Cardinal.add_eq_left hq (le_trans Cardinal.one_le_aleph0 hq)]
  have hA_diff_card : Cardinal.mk ↑(A \ {x}) = Cardinal.mk X := by
    have hA_eq : A = insert x (A \ {x}) := by
      rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem (hA'_sub hxA')]
    have hnot : x ∉ A \ {x} := fun h ↦ h.2 rfl
    have h1 : Cardinal.mk ↑(A \ {x}) + 1 = Cardinal.mk X := by
      rw [← Cardinal.mk_insert hnot, ← hA_eq, hA_card]
    by_cases hfin : Cardinal.mk ↑(A \ {x}) < Cardinal.aleph0
    · exfalso
      have hlt : Cardinal.mk ↑(A \ {x}) + 1 < Cardinal.aleph0 :=
        Cardinal.add_lt_aleph0 hfin Cardinal.one_lt_aleph0
      rw [h1] at hlt
      exact not_lt_of_ge hp_inf hlt
    · have hinf : Cardinal.aleph0 ≤ Cardinal.mk ↑(A \ {x}) := not_lt.mp hfin
      rw [Cardinal.add_eq_left hinf (le_trans Cardinal.one_le_aleph0 hinf)] at h1
      exact h1
  have hB'x_compl_card : Cardinal.mk ↑(insert x B')ᶜ = Cardinal.mk X := by
    apply le_antisymm (Cardinal.mk_subtype_le _)
    have hsub : A \ {x} ⊆ (insert x B')ᶜ := by
      rintro z ⟨hzA, hzx⟩ (rfl | hzB')
      · exact hzx rfl
      · exact Set.disjoint_left.mp hAB_disj hzA (hB'_sub hzB')
    calc Cardinal.mk X = Cardinal.mk ↑(A \ {x}) := hA_diff_card.symm
      _ ≤ Cardinal.mk ↑(insert x B')ᶜ := Cardinal.mk_le_mk_of_subset hsub
  obtain ⟨f, hf⟩ := exists_baerLevi_of_compl_eq hq hA'_card hA'_compl_card
  obtain ⟨g, hg⟩ := exists_baerLevi_of_compl_eq hq hB'x_card hB'x_compl_card
  obtain ⟨h, hh⟩ := exists_baerLevi_of_compl_eq hq hB'_card hB'_compl_card
  have hfg : (f, g) ∈ baerLeviRho X q hq := by
    rw [mem_baerLeviRho_iff, hf, hg]
    exact ⟨x, hxA', Or.inl rfl⟩
  have hgh : (g, h) ∈ baerLeviRho X q hq := by
    rw [mem_baerLeviRho_iff, hg, hh]
    exact ⟨y, Or.inr hyB', hyB'⟩
  have hfh : (f, h) ∈ baerLeviRho X q hq :=
    isTransitiveSubsemigroup_iff.mp htrans hfg hgh
  rw [mem_baerLeviRho_iff, hf, hh] at hfh
  rcases hfh with ⟨z, hzA', hzB'⟩
  exact Set.disjoint_left.mp hAB_disj (hA'_sub hzA') (hB'_sub hzB')

/-- **Theorem 3.3 (`\label{Baer Levi}`, lines 457–476)**: For any infinite cardinal $q$ and type
$X$ with $q \le |X|$, the generalized Baer–Levi semigroup `BaerLevi X q hq` is not DSC. -/
theorem not_isDSC_baerLevi {X : Type u} {q : Cardinal.{u}} (hq : Cardinal.aleph0 ≤ q)
    (hqp : q ≤ Cardinal.mk X) : ¬ IsDSC (BaerLevi X q hq) := by
  intro hDSC
  have hcon := isDSC_iff.mp hDSC (baerLeviRho X q hq) (isDiagonalSubsemigroup_baerLeviRho X q hq)
  exact not_isTransitiveSubsemigroup_baerLeviRho hq hqp
    (isCongruenceSubsemigroup_iff.mp hcon).2.2

/-- **Theorem 3.3 (`\label{Baer Levi}`, cardinal form, lines 457–476)**: For any two infinite
cardinals $p \ge q$, the generalized Baer–Levi semigroup $B(p, q)$ is not DSC. -/
theorem not_isDSC_baerLeviCard {p q : Cardinal.{u}} (hq : Cardinal.aleph0 ≤ q) (hqp : q ≤ p) :
    ¬ IsDSC (BaerLeviCard p q hq) :=
  not_isDSC_baerLevi hq (by rwa [Cardinal.mk_out])

end BaerLeviDSC

end Papers.arxiv_2504_02428
