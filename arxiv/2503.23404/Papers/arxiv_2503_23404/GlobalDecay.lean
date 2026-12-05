module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumou Fei, Dor Minzer, Shuo Wang,
   "Multi-Pass Streaming Lower Bounds for Approximating Max-Cut", arXiv:2503.23404,
   https://arxiv.org/abs/2503.23404. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23404.GlobalHypercontractivity
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourier Decay of Global Sets (Lemma 3.4)

This module formalizes Subsection 4.6 (`global_hypercontractivity.tex:403-455`) and proves
Lemma 3.4 (`global_rectangle.tex:259-261`, `lem:global-decay`) from *Multi-Pass Streaming Lower
Bounds for Approximating Max-Cut* (`arXiv:2503.23404`): a global subset `A ⊆ Ω^{U, m}` of size
`2^{-w} |Ω^{U, m}|` induces a `(w/2, 0, 2)`-decaying normalized bipartition density on `𝔽₂^U`.
-/

public section

namespace Papers.arxiv_2503_23404

open Finset
open scoped BigOperators

/-! ### Proof of Lemma 3.4 (`lem:global-decay`) -/

section GlobalImpliesDecay

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The collection `ℳ(S)` of perfect matchings on vertex subset `S ⊆ U`
(`global_hypercontractivity.tex:419`). -/
def perfectMatchings (S : Finset U) : Finset (Finset (Edge U)) :=
  univ.filter fun M => IsMatching M ∧ incidentVertices M = S

@[simp] theorem mem_perfectMatchings {S : Finset U} {M : Finset (Edge U)} :
    M ∈ perfectMatchings S ↔ IsMatching M ∧ incidentVertices M = S := by
  simp [perfectMatchings]

/-- Exact size of `L(y)` for a labeled matching `y ∈ Ω^{U, m}`: `|L(y)| = 2^{|U| - m}`
(`global_rectangle.tex:27`). -/
theorem card_affineSubspace_labeledMatching {m : ℕ} (y : LabeledMatching U m) :
    (affineSubspace y.toFun).card = 2 ^ (Fintype.card U - m) := by
  -- Biject `L(y)` with `({u // u ∉ N(supp y)} → Bool) × (supp y → Bool)` by fixing a canonical
  -- endpoint of each edge in `supp y`
  have hdisj : Fintype.card U =
      Fintype.card {u : U // u ∉ incidentVertices (supp y.toFun)} + (supp y.toFun).card +
        (supp y.toFun).card := by
    have := card_compl_incidentVertices y.isMatching_supp
    have h2 : 2 * (supp y.toFun).card ≤ Fintype.card U := by
      have hle : (incidentVertices (supp y.toFun)).card ≤ Fintype.card U := card_le_univ _
      rw [card_incidentVertices y.isMatching_supp] at hle; exact hle
    omega
  -- Pick the two endpoints of each edge `e ∈ supp y.toFun`
  let endpts : ∀ e : Edge U, {p : U × U // p.1 ≠ p.2 ∧ e.1 = s(p.1, p.2)} := fun e =>
    have h2 := Finset.card_eq_two.mp (Sym2.card_toFinset_of_not_isDiag e.1 e.2)
    ⟨(h2.choose, h2.choose_spec.choose), h2.choose_spec.choose_spec.1, by
      apply Sym2.ext
      intro u
      conv_lhs => rw [← Sym2.mem_toFinset, h2.choose_spec.choose_spec.2]
      simp [Sym2.mem_iff]⟩
  -- Map `x ∈ L(y)` to `(free bits, first-endpoint bit for each e ∈ supp y)`
  have hbij : (affineSubspace y.toFun).card =
      Fintype.card ({u : U // u ∉ incidentVertices (supp y.toFun)} → Bool) *
        Fintype.card (supp y.toFun → Bool) := by
    rw [← Fintype.card_prod]
    refine Finset.card_bij
      (fun x _ => (fun u => x u.1, fun e => x (endpts e.1).1.1)) ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro x₁ hx₁ x₂ hx₂ heq
      have hfree := congrFun (congrArg Prod.fst heq)
      have hfirst := congrFun (congrArg Prod.snd heq)
      funext u
      by_cases hu : u ∈ incidentVertices (supp y.toFun)
      · obtain ⟨e, heS, hue⟩ := mem_incidentVertices.mp hu
        have h12 := (endpts e).2.2
        rw [h12, Sym2.mem_iff] at hue
        rcases hue with rfl | rfl
        · exact hfirst ⟨e, heS⟩
        · have hc₁ := (mem_affineSubspace.mp hx₁) e _ _ h12
          have hc₂ := (mem_affineSubspace.mp hx₂) e _ _ h12
          have hne : y.toFun e ≠ .zero := mem_supp.mp heS
          have hfst : x₁ (endpts e).1.1 = x₂ (endpts e).1.1 := hfirst ⟨e, heS⟩
          cases hy : y.toFun e
          · have a1 := hc₁.2 hy; have a2 := hc₂.2 hy
            rw [hfst] at a1
            generalize x₁ (endpts e).1.2 = b₁ at a1 ⊢
            generalize x₂ (endpts e).1.2 = b₂ at a2 ⊢
            generalize x₂ (endpts e).1.1 = b₀ at a1 a2
            cases b₀ <;> cases b₁ <;> cases b₂ <;> simp_all
          · exact absurd hy hne
          · have a1 := hc₁.1 hy; have a2 := hc₂.1 hy
            rw [← a1, ← a2, hfst]
      · exact hfree ⟨u, hu⟩
    · rintro ⟨f, g⟩ _
      -- Construct `x` from `(f, g)`
      let x : U → Bool := fun u =>
        if h : u ∈ incidentVertices (supp y.toFun) then
          let e := (mem_incidentVertices.mp h).choose
          let he := (mem_incidentVertices.mp h).choose_spec.1
          if u = (endpts e).1.1 then g ⟨e, he⟩
          else if y.toFun e = .pos then g ⟨e, he⟩ else !(g ⟨e, he⟩)
        else f ⟨u, h⟩
      have hunique (e : Edge U) (he : e ∈ supp y.toFun) (u : U) (hu : u ∈ e.1) :
          (mem_incidentVertices.mp (mem_incidentVertices.mpr ⟨e, he, hu⟩)).choose = e := by
        have hspec := (mem_incidentVertices.mp (mem_incidentVertices.mpr ⟨e, he, hu⟩)).choose_spec
        by_contra hne
        exact y.isMatching_supp _ hspec.1 e he hne u hspec.2 hu
      have hx_fst (e : Edge U) (he : e ∈ supp y.toFun) : x (endpts e).1.1 = g ⟨e, he⟩ := by
        have hu : (endpts e).1.1 ∈ e.1 :=
          Eq.mpr (congrArg ((endpts e).1.1 ∈ ·) (endpts e).2.2) (Sym2.mem_mk_left _ _)
        have hinc : (endpts e).1.1 ∈ incidentVertices (supp y.toFun) :=
          mem_incidentVertices.mpr ⟨e, he, hu⟩
        simp only [x, dite_eq_left hinc]
        have heq := hunique e he (endpts e).1.1 hu
        have hsub : (⟨(mem_incidentVertices.mp hinc).choose,
            (mem_incidentVertices.mp hinc).choose_spec.1⟩ : supp y.toFun) = ⟨e, he⟩ :=
          Subtype.ext heq
        rw [hsub, heq]
        simp
      have hx_snd (e : Edge U) (he : e ∈ supp y.toFun) :
          x (endpts e).1.2 = if y.toFun e = .pos then g ⟨e, he⟩ else !(g ⟨e, he⟩) := by
        have hu : (endpts e).1.2 ∈ e.1 :=
          Eq.mpr (congrArg ((endpts e).1.2 ∈ ·) (endpts e).2.2) (Sym2.mem_mk_right _ _)
        have hinc : (endpts e).1.2 ∈ incidentVertices (supp y.toFun) :=
          mem_incidentVertices.mpr ⟨e, he, hu⟩
        simp only [x, dite_eq_left hinc]
        have heq := hunique e he (endpts e).1.2 hu
        have hne : (endpts e).1.2 ≠ (endpts e).1.1 := (endpts e).2.1.symm
        have hsub : (⟨(mem_incidentVertices.mp hinc).choose,
            (mem_incidentVertices.mp hinc).choose_spec.1⟩ : supp y.toFun) = ⟨e, he⟩ :=
          Subtype.ext heq
        rw [hsub, heq]
        simp [hne]
      refine ⟨x, ?_, ?_⟩
      · rw [mem_affineSubspace]
        intro e u v huv
        by_cases he : e ∈ supp y.toFun
        · have hpair : s(u, v) = s((endpts e).1.1, (endpts e).1.2) := huv.symm.trans (endpts e).2.2
          rw [Sym2.eq_iff] at hpair
          have h1 := hx_fst e he
          have h2 := hx_snd e he
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · constructor
            · intro hp; rw [h1, h2]; simp [hp]
            · intro hn; rw [h1, h2]; simp only [hn, reduceCtorEq, ↓reduceIte]
              cases g ⟨e, he⟩ <;> decide
          · constructor
            · intro hp; rw [h1, h2]; simp [hp]
            · intro hn; rw [h1, h2]; simp only [hn, reduceCtorEq, ↓reduceIte]
              cases g ⟨e, he⟩ <;> decide
        · have hz : y.toFun e = .zero := by by_contra h; exact he (mem_supp.mpr h)
          simp [hz]
      · apply Prod.ext
        · funext u; simp only [x, dite_eq_right u.2]
        · funext e; exact hx_fst e.1 e.2
  rw [hbij, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, ← pow_add, Fintype.card_coe]
  congr 1; have := y.card_supp; omega

/-- Character average on an affine subspace `L(y)` (`global_hypercontractivity.tex:419-427`,
equation (4.3)):
`|L(y)|⁻¹ ∑_{x ∈ L(y)} χ_S(x) = ∑_{M ∈ ℳ(S)} y^M`. -/
theorem avg_chi_affineSubspace {m : ℕ} (y : LabeledMatching U m) (S : Finset U) :
    ((affineSubspace y.toFun).card : ℝ)⁻¹ *
        ∑ x ∈ affineSubspace y.toFun, Cslib.BitString.chi ℝ S x =
      ∑ M ∈ perfectMatchings S, monomialEval M y := by
  have hLy_pos : 0 < (affineSubspace y.toFun).card := by
    rw [card_affineSubspace_labeledMatching]; positivity
  -- Case 1: some edge of `supp y` straddles `S`
  by_cases hstrad : ∃ e ∈ supp y.toFun, (∃ u ∈ e.1, u ∈ S) ∧ (∃ v ∈ e.1, v ∉ S)
  · obtain ⟨e, heS, ⟨u₀, hu₀e, hu₀S⟩, ⟨v₀, hv₀e, hv₀nS⟩⟩ := hstrad
    -- Flip `x` on the two endpoints of `e`
    let flip : (U → Bool) ≃ (U → Bool) :=
      Equiv.ofBijective (fun x w => if w ∈ e.1 then !x w else x w)
        (Function.Involutive.bijective fun x => by funext w; by_cases h : w ∈ e.1 <;> simp [h])
    have hpres (x : U → Bool) (hx : x ∈ affineSubspace y.toFun) :
        flip x ∈ affineSubspace y.toFun := by
      rw [mem_affineSubspace] at hx ⊢
      intro f a b hab
      by_cases hfe : f = e
      · subst hfe
        have ha : a ∈ f.1 := by rw [hab]; simp
        have hb : b ∈ f.1 := by rw [hab]; simp
        have hfx := hx f a b hab
        change (y.toFun f = .pos →
          (if a ∈ f.1 then !x a else x a) = (if b ∈ f.1 then !x b else x b)) ∧
          (y.toFun f = .neg → (if a ∈ f.1 then !x a else x a) ≠ (if b ∈ f.1 then !x b else x b))
        simp only [ha, hb, ↓reduceIte]
        exact ⟨fun hp => congrArg Bool.not (hfx.1 hp),
          fun hn heq => hfx.2 hn (by cases x a <;> cases x b <;> simp_all)⟩
      · by_cases hfS : f ∈ supp y.toFun
        · have ha : a ∉ e.1 := fun hae =>
            y.isMatching_supp f hfS e heS hfe a (by rw [hab]; simp) hae
          have hb : b ∉ e.1 := fun hbe =>
            y.isMatching_supp f hfS e heS hfe b (by rw [hab]; simp) hbe
          have hfx := hx f a b hab
          change (y.toFun f = .pos →
            (if a ∈ e.1 then !x a else x a) = (if b ∈ e.1 then !x b else x b)) ∧
            (y.toFun f = .neg → (if a ∈ e.1 then !x a else x a) ≠ (if b ∈ e.1 then !x b else x b))
          simpa only [ha, hb, ↓reduceIte] using hfx
        · have hz : y.toFun f = .zero := by by_contra h; exact hfS (mem_supp.mpr h)
          simp [hz]
    have hneg (x : U → Bool) :
        Cslib.BitString.chi ℝ S (flip x) = -Cslib.BitString.chi ℝ S x := by
      have he_eq : e.1 = s(u₀, v₀) := by
        have hne : u₀ ≠ v₀ := fun h => hv₀nS (h ▸ hu₀S)
        have hsub : ({u₀, v₀} : Finset U) ⊆ e.1.toFinset := by
          intro w hw; simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl <;> exact Sym2.mem_toFinset.mpr ‹_›
        have heq_f : ({u₀, v₀} : Finset U) = e.1.toFinset :=
          Finset.eq_of_subset_of_card_le hsub
            (by rw [Sym2.card_toFinset_of_not_isDiag e.1 e.2, card_pair hne])
        apply Sym2.ext; intro w; rw [← Sym2.mem_toFinset, ← heq_f]; simp [Sym2.mem_iff]
      simp only [Cslib.BitString.chi_eq_prod_signVal]
      rw [← mul_prod_erase S _ hu₀S,
        ← mul_prod_erase S (fun i => Cslib.BitString.signVal (x i)) hu₀S]
      have h0 : Cslib.BitString.signVal (flip x u₀) = -Cslib.BitString.signVal (x u₀) := by
        change Cslib.BitString.signVal (if u₀ ∈ e.1 then !x u₀ else x u₀) = _
        simp only [hu₀e, ↓reduceIte]
        cases x u₀ <;> norm_num [Cslib.BitString.signVal]
      have hrest : ∏ i ∈ S.erase u₀, Cslib.BitString.signVal (flip x i) =
          ∏ i ∈ S.erase u₀, Cslib.BitString.signVal (x i) := by
        refine prod_congr rfl fun i hi => ?_
        have hnot : i ∉ e.1 := by
          rw [he_eq, Sym2.mem_iff]; rintro (rfl | rfl)
          · exact (mem_erase.mp hi).1 rfl
          · exact hv₀nS (mem_erase.mp hi).2
        change Cslib.BitString.signVal (if i ∈ e.1 then !x i else x i) = _
        simp [hnot]
      rw [h0, hrest]; ring
    have hflip_inv (x : U → Bool) : flip (flip x) = x := by
      funext w
      change (if w ∈ e.1 then !(if w ∈ e.1 then !x w else x w) else
        (if w ∈ e.1 then !x w else x w)) = x w
      by_cases h : w ∈ e.1 <;> simp [h]
    have hlhs0 : ∑ x ∈ affineSubspace y.toFun, Cslib.BitString.chi ℝ S x = 0 := by
      have hsum : ∑ x ∈ affineSubspace y.toFun, Cslib.BitString.chi ℝ S x =
          ∑ x ∈ affineSubspace y.toFun, -Cslib.BitString.chi ℝ S x := by
        calc ∑ x ∈ affineSubspace y.toFun, Cslib.BitString.chi ℝ S x
            = ∑ x ∈ affineSubspace y.toFun, Cslib.BitString.chi ℝ S (flip x) := by
              refine Finset.sum_bij (fun x _ => flip x) (fun x hx => hpres x hx)
                (fun _ _ _ _ h => flip.injective h)
                (fun x hx => ⟨flip x, hpres x hx, hflip_inv x⟩)
                (fun x _ => by rw [hflip_inv x])
          _ = ∑ x ∈ affineSubspace y.toFun, -Cslib.BitString.chi ℝ S x :=
              sum_congr rfl fun x _ => hneg x
      rw [sum_neg_distrib] at hsum; linarith
    have hrhs0 : ∑ M ∈ perfectMatchings S, monomialEval M y = 0 := by
      refine sum_eq_zero fun M hM => ?_
      by_cases hsub : M ⊆ supp y.toFun
      · exfalso
        have hu₀M : u₀ ∈ incidentVertices M := (mem_perfectMatchings.mp hM).2.symm ▸ hu₀S
        obtain ⟨f, hfM, hu₀f⟩ := mem_incidentVertices.mp hu₀M
        have hfe : f = e := by
          by_contra hne
          exact y.isMatching_supp f (hsub hfM) e heS hne u₀ hu₀f hu₀e
        subst hfe
        exact hv₀nS ((mem_perfectMatchings.mp hM).2 ▸ mem_incidentVertices.mpr ⟨f, hfM, hv₀e⟩)
      · rw [Finset.not_subset] at hsub
        obtain ⟨f, hfM, hfn⟩ := hsub
        have hz : y.toFun f = .zero := by by_contra h; exact hfn (mem_supp.mpr h)
        rw [monomialEval_apply]
        exact prod_eq_zero hfM (by simp [hz])
    rw [hlhs0, hrhs0, mul_zero]
  -- Case 2: some vertex of `S` is unmatched in `supp y`
  · by_cases hunm : ∃ u ∈ S, u ∉ incidentVertices (supp y.toFun)
    · obtain ⟨u₀, hu₀S, hu₀n⟩ := hunm
      let flip : (U → Bool) ≃ (U → Bool) :=
        Equiv.ofBijective (fun x w => if w = u₀ then !x w else x w)
          (Function.Involutive.bijective fun x => by funext w; by_cases h : w = u₀ <;> simp [h])
      have hpres (x : U → Bool) (hx : x ∈ affineSubspace y.toFun) :
          flip x ∈ affineSubspace y.toFun := by
        rw [mem_affineSubspace] at hx ⊢
        intro f a b hab
        by_cases hfS : f ∈ supp y.toFun
        · have ha : a ≠ u₀ :=
          fun h => hu₀n (mem_incidentVertices.mpr ⟨f, hfS, by rw [← h, hab]; simp⟩)
          have hb : b ≠ u₀ :=
            fun h => hu₀n (mem_incidentVertices.mpr ⟨f, hfS, by rw [← h, hab]; simp⟩)
          have hfx := hx f a b hab
          change (y.toFun f = .pos →
            (if a = u₀ then !x a else x a) = (if b = u₀ then !x b else x b)) ∧
            (y.toFun f = .neg → (if a = u₀ then !x a else x a) ≠ (if b = u₀ then !x b else x b))
          simpa only [ha, hb, ↓reduceIte] using hfx
        · have hz : y.toFun f = .zero := by by_contra h; exact hfS (mem_supp.mpr h)
          simp [hz]
      have hneg (x : U → Bool) :
          Cslib.BitString.chi ℝ S (flip x) = -Cslib.BitString.chi ℝ S x := by
        simp only [Cslib.BitString.chi_eq_prod_signVal]
        rw [← mul_prod_erase S _ hu₀S,
          ← mul_prod_erase S (fun i => Cslib.BitString.signVal (x i)) hu₀S]
        have h0 : Cslib.BitString.signVal (flip x u₀) = -Cslib.BitString.signVal (x u₀) := by
          change Cslib.BitString.signVal (if u₀ = u₀ then !x u₀ else x u₀) = _
          simp only [↓reduceIte]; cases x u₀ <;> norm_num [Cslib.BitString.signVal]
        have hrest : ∏ i ∈ S.erase u₀, Cslib.BitString.signVal (flip x i) =
            ∏ i ∈ S.erase u₀, Cslib.BitString.signVal (x i) := by
          refine prod_congr rfl fun i hi => ?_
          change Cslib.BitString.signVal (if i = u₀ then !x i else x i) = _
          simp [ne_of_mem_erase hi]
        rw [h0, hrest]; ring
      have hflip_inv (x : U → Bool) : flip (flip x) = x := by
        funext w
        change (if w = u₀ then !(if w = u₀ then !x w else x w) else
          (if w = u₀ then !x w else x w)) = x w
        by_cases h : w = u₀ <;> simp [h]
      have hlhs0 : ∑ x ∈ affineSubspace y.toFun, Cslib.BitString.chi ℝ S x = 0 := by
        have hsum : ∑ x ∈ affineSubspace y.toFun, Cslib.BitString.chi ℝ S x =
            ∑ x ∈ affineSubspace y.toFun, -Cslib.BitString.chi ℝ S x := by
          calc ∑ x ∈ affineSubspace y.toFun, Cslib.BitString.chi ℝ S x
              = ∑ x ∈ affineSubspace y.toFun, Cslib.BitString.chi ℝ S (flip x) := by
                refine Finset.sum_bij (fun x _ => flip x) (fun x hx => hpres x hx)
                  (fun _ _ _ _ h => flip.injective h)
                  (fun x hx => ⟨flip x, hpres x hx, hflip_inv x⟩)
                  (fun x _ => by rw [hflip_inv x])
            _ = ∑ x ∈ affineSubspace y.toFun, -Cslib.BitString.chi ℝ S x :=
                sum_congr rfl fun x _ => hneg x
        rw [sum_neg_distrib] at hsum; linarith
      have hrhs0 : ∑ M ∈ perfectMatchings S, monomialEval M y = 0 := by
        refine sum_eq_zero fun M hM => ?_
        by_cases hsub : M ⊆ supp y.toFun
        · exfalso
          have hu₀M : u₀ ∈ incidentVertices M := (mem_perfectMatchings.mp hM).2.symm ▸ hu₀S
          obtain ⟨f, hfM, hu₀f⟩ := mem_incidentVertices.mp hu₀M
          exact hu₀n (mem_incidentVertices.mpr ⟨f, hsub hfM, hu₀f⟩)
        · rw [Finset.not_subset] at hsub
          obtain ⟨f, hfM, hfn⟩ := hsub
          have hz : y.toFun f = .zero := by by_contra h; exact hfn (mem_supp.mpr h)
          rw [monomialEval_apply]
          exact prod_eq_zero hfM (by simp [hz])
      rw [hlhs0, hrhs0, mul_zero]
    -- Case 3: `M₀ = (supp y).filter (e ⊆ S)` is a perfect matching of `S`
    · push Not at hstrad hunm
      let M₀ : Finset (Edge U) := (supp y.toFun).filter fun e => ∀ u ∈ e.1, u ∈ S
      have hM₀_pm : M₀ ∈ perfectMatchings S := by
        rw [mem_perfectMatchings]
        refine ⟨y.isMatching_supp.subset (filter_subset _ _), ?_⟩
        ext u
        simp only [mem_incidentVertices, M₀, mem_filter]
        constructor
        · rintro ⟨e, ⟨_, hall⟩, hue⟩; exact hall u hue
        · intro huS
          obtain ⟨e, heS, hue⟩ := mem_incidentVertices.mp (hunm u huS)
          exact ⟨e, ⟨heS, fun v hve => hstrad e heS ⟨u, hue, huS⟩ v hve⟩, hue⟩
      have hchi_const (x : U → Bool) (hx : x ∈ affineSubspace y.toFun) :
          Cslib.BitString.chi ℝ S x = monomialEval M₀ y := by
        simp only [Cslib.BitString.chi, monomialEval_apply]
        have hS_eq : S = M₀.biUnion fun e => e.1.toFinset := by
          ext u
          rw [← (mem_perfectMatchings.mp hM₀_pm).2, mem_incidentVertices, mem_biUnion]
          exact ⟨fun ⟨e, he, hu⟩ => ⟨e, he, Sym2.mem_toFinset.mpr hu⟩,
            fun ⟨e, he, hu⟩ => ⟨e, he, Sym2.mem_toFinset.mp hu⟩⟩
        have hdisj : Set.PairwiseDisjoint (M₀ : Set (Edge U)) (fun e => e.1.toFinset) := by
          intro e₁ h₁ e₂ h₂ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro u hu₁ hu₂
          exact (mem_perfectMatchings.mp hM₀_pm).1 e₁ h₁ e₂ h₂ hne u
            (Sym2.mem_toFinset.mp hu₁) (Sym2.mem_toFinset.mp hu₂)
        rw [hS_eq, Finset.prod_biUnion hdisj]
        refine prod_congr rfl fun e he => ?_
        have h2 := Finset.card_eq_two.mp (Sym2.card_toFinset_of_not_isDiag e.1 e.2)
        obtain ⟨a, b, hab, he_set⟩ := h2
        have he_eq : e.1 = s(a, b) := by
          apply Sym2.ext; intro w; rw [← Sym2.mem_toFinset, he_set]; simp [Sym2.mem_iff]
        rw [he_set, prod_pair hab]
        have hcons := (mem_affineSubspace.mp hx) e a b he_eq
        have hne : y.toFun e ≠ .zero := mem_supp.mp (mem_filter.mp he).1
        cases hy : y.toFun e
        · have hdiff := hcons.2 hy
          cases ha : x a <;> cases hb : x b <;> simp_all
        · exact absurd hy hne
        · have hsame := hcons.1 hy
          cases ha : x a <;> cases hb : x b <;> simp_all
      have huniq : ∀ M ∈ perfectMatchings S, M ≠ M₀ → monomialEval M y = 0 := by
        intro M hM hne
        have hnot_sub : ¬(M ⊆ supp y.toFun) := by
          intro hsub
          apply hne
          ext e
          constructor
          · intro heM
            refine mem_filter.mpr ⟨hsub heM, fun u hue => ?_⟩
            rw [← (mem_perfectMatchings.mp hM).2]
            exact mem_incidentVertices.mpr ⟨e, heM, hue⟩
          · intro heM₀
            have h2 := Finset.card_eq_two.mp (Sym2.card_toFinset_of_not_isDiag e.1 e.2)
            obtain ⟨u, _, _, he_set⟩ := h2
            have hue : u ∈ e.1 := Sym2.mem_toFinset.mp (by rw [he_set]; simp)
            have huS : u ∈ S := (mem_filter.mp heM₀).2 u hue
            have huM : u ∈ incidentVertices M := (mem_perfectMatchings.mp hM).2.symm ▸ huS
            obtain ⟨f, hfM, huf⟩ := mem_incidentVertices.mp huM
            have hfe : f = e := by
              by_contra hne'
              exact y.isMatching_supp f (hsub hfM) e (mem_filter.mp heM₀).1 hne' u huf hue
            exact hfe ▸ hfM
        rw [Finset.not_subset] at hnot_sub
        obtain ⟨f, hfM, hfn⟩ := hnot_sub
        have hz : y.toFun f = .zero := by by_contra h; exact hfn (mem_supp.mpr h)
        rw [monomialEval_apply]
        exact prod_eq_zero hfM (by simp [hz])
      rw [sum_congr rfl hchi_const, sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ (by positivity)]
      rw [Finset.sum_eq_single M₀ (fun M hM hne => huniq M hM hne) (fun h => absurd hM₀_pm h)]

/-- The number of perfect matchings on a `2 * d`-element set equals `|ℳ_{Fin (2 * d), d}|`. -/
theorem card_perfectMatchings_eq {S : Finset U} {d : ℕ} (hS : S.card = 2 * d) :
    (perfectMatchings S).card = (matchings (Fin (2 * d)) d).card := by
  have hbij : (perfectMatchings S).card = (matchings {u : U // u ∈ S} d).card := by
    refine Finset.card_bij
      (fun M _ => univ.filter fun e' : Edge {u : U // u ∈ S} => liftEdge e' ∈ M) ?_ ?_ ?_
    · intro M hM
      rcases mem_perfectMatchings.mp hM with ⟨hMm, hinc⟩
      have hmap : (univ.filter fun e' : Edge {u : U // u ∈ S} => liftEdge e' ∈ M).map
          (liftEdgeEmb fun u => u ∈ S) = M := by
        ext e
        simp only [mem_map, mem_filter, mem_univ, true_and, liftEdgeEmb_apply]
        constructor
        · rintro ⟨e', he', rfl⟩; exact he'
        · intro heM
          have hP : ∀ u ∈ e.1, u ∈ S := fun u hu => hinc ▸ mem_incidentVertices.mpr ⟨e, heM, hu⟩
          exact ⟨unliftEdge e hP, by rwa [liftEdge_unliftEdge], liftEdge_unliftEdge e hP⟩
      rw [mem_matchings]
      refine ⟨?_, ?_⟩
      · intro e₁ h₁ e₂ h₂ hne v hv₁ hv₂
        exact hMm _ (mem_filter.mp h₁).2 _ (mem_filter.mp h₂).2
          (fun h => hne (liftEdge_injective h)) v.1
          ((mem_liftEdge_iff e₁ v.1).mpr ⟨v.2, hv₁⟩) ((mem_liftEdge_iff e₂ v.1).mpr ⟨v.2, hv₂⟩)
      · have hcard := congrArg Finset.card hmap
        rw [card_map] at hcard
        have h2M := card_incidentVertices hMm
        rw [hinc, hS] at h2M
        omega
    · intro M₁ hM₁ M₂ hM₂ hEq
      have hmap (M : Finset (Edge U)) (hM : M ∈ perfectMatchings S) :
          (univ.filter fun e' : Edge {u : U // u ∈ S} => liftEdge e' ∈ M).map
            (liftEdgeEmb fun u => u ∈ S) = M := by
        ext e; simp only [mem_map, mem_filter, mem_univ, true_and, liftEdgeEmb_apply]
        exact ⟨fun ⟨_, he', h⟩ => h ▸ he', fun heM => by
          have hP : ∀ u ∈ e.1, u ∈ S := fun u hu =>
            (mem_perfectMatchings.mp hM).2 ▸ mem_incidentVertices.mpr ⟨e, heM, hu⟩
          exact ⟨unliftEdge e hP, by rwa [liftEdge_unliftEdge], liftEdge_unliftEdge e hP⟩⟩
      rw [← hmap M₁ hM₁, ← hmap M₂ hM₂, hEq]
    · intro T hT
      refine ⟨T.map (liftEdgeEmb fun u => u ∈ S), ?_, ?_⟩
      · rw [mem_perfectMatchings]
        have hTm : IsMatching (T.map (liftEdgeEmb fun u => u ∈ S)) := by
          intro e₁ h₁ e₂ h₂ hne u hu₁ hu₂
          rcases mem_map.mp h₁ with ⟨e₁', he₁', rfl⟩
          rcases mem_map.mp h₂ with ⟨e₂', he₂', rfl⟩
          rw [liftEdgeEmb_apply] at hu₁ hu₂
          obtain ⟨hu, hu₁'⟩ := (mem_liftEdge_iff e₁' u).mp hu₁
          obtain ⟨_, hu₂'⟩ := (mem_liftEdge_iff e₂' u).mp hu₂
          exact (mem_matchings.mp hT).1 e₁' he₁' e₂' he₂' (fun h => hne (by rw [h])) ⟨u,
            hu⟩ hu₁' hu₂'
        refine ⟨hTm, ?_⟩
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro u hu
          obtain ⟨e, he, hue⟩ := mem_incidentVertices.mp hu
          rcases mem_map.mp he with ⟨e', _, rfl⟩
          rw [liftEdgeEmb_apply] at hue
          exact ((mem_liftEdge_iff e' u).mp hue).1
        · rw [card_incidentVertices hTm, card_map, (mem_matchings.mp hT).2, hS]
      · ext e'
        simp only [mem_filter, mem_univ, true_and, mem_map, liftEdgeEmb_apply]
        exact ⟨fun ⟨e'', he'', heq⟩ => liftEdge_injective heq ▸ he'', fun he' => ⟨e', he', rfl⟩⟩
  rw [hbij, card_matchings_eq_fin, Fintype.card_coe, hS]

/-- Elementary upper bound `C(m, d) ≤ (3 * m / d)^d` for `d ≥ 1`. -/
theorem choose_le_three_div_pow (m d : ℕ) (hd : 1 ≤ d) :
    (m.choose d : ℝ) ≤ (3 * (m : ℝ) / (d : ℝ)) ^ d := by
  have h1 : ((m.choose d : ℕ) : ℝ) * (d.factorial : ℝ) ≤ (m : ℝ) ^ d := by
    exact_mod_cast (by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow m d : m.choose d * d.factorial ≤ m ^ d)
  have h2 : ((d : ℝ) / 3) ^ d ≤ (d.factorial : ℝ) := by
    -- From `exp d ≥ d^d / d!` and `exp 1 ≤ 3`
    have hexp_ge : (d : ℝ) ^ d / (d.factorial : ℝ) ≤ Real.exp (d : ℝ) :=
      Real.pow_div_factorial_le_exp (d : ℝ) (Nat.cast_nonneg d) d
    have hexp_le : Real.exp (d : ℝ) ≤ (3 : ℝ) ^ d := by
      rw [show (d : ℝ) = (d : ℕ) * (1 : ℝ) by ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) d
    have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := by positivity
    rw [div_pow, div_le_iff₀ (by positivity)]
    have hmul := (div_le_iff₀ hfac_pos).mp (hexp_ge.trans hexp_le)
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := by positivity
  rw [div_pow, mul_pow, le_div_iff₀ (by positivity)]
  calc (m.choose d : ℝ) * (d : ℝ) ^ d
      = ((m.choose d : ℝ) * (d.factorial : ℝ)) * ((d : ℝ) ^ d / (d.factorial : ℝ)) := by field_simp
    _ ≤ (m : ℝ) ^ d * (3 : ℝ) ^ d := by
        refine mul_le_mul h1 ?_ (by positivity) (by positivity)
        rw [div_le_iff₀ hfac_pos]
        rw [div_pow] at h2
        have h3 := (div_le_iff₀ (by positivity : (0 : ℝ) < 3 ^ d)).mp h2
        linarith
    _ = (3 : ℝ) ^ d * (m : ℝ) ^ d := by ring

/-- Elementary lower bound `(n / k)^k ≤ C(n, k)` for `1 ≤ k ≤ n`. -/
theorem pow_div_le_choose (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ((n : ℝ) / (k : ℝ)) ^ k ≤ (n.choose k : ℝ) := by
  have hprod : ∀ j : ℕ, j ≤ k → ((n : ℝ) / (k : ℝ)) ^ j ≤
      ((n.descFactorial j : ℕ) : ℝ) / ((k.descFactorial j : ℕ) : ℝ) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' : j < k := by omega
      have hjn : j < n := by omega
      have hdesc_n : n.descFactorial (j + 1) = (n - j) * n.descFactorial j :=
        Nat.descFactorial_succ n j
      have hdesc_k : k.descFactorial (j + 1) = (k - j) * k.descFactorial j :=
        Nat.descFactorial_succ k j
      have hstep : (n : ℝ) / (k : ℝ) ≤ ((n - j : ℕ) : ℝ) / ((k - j : ℕ) : ℝ) := by
        have hkj_pos : (0 : ℝ) < ((k - j : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - j by omega)
        rw [div_le_div_iff₀ (by positivity) hkj_pos]
        have hnat : n * (k - j) ≤ (n - j) * k := by
          have : n * (k - j) + n * j = n * k := by
            rw [← mul_add, Nat.sub_add_cancel hj'.le]
          have : (n - j) * k + j * k = n * k := by
            rw [← add_mul, Nat.sub_add_cancel hjn.le]
          have : j * k ≤ n * j := by nlinarith
          omega
        exact_mod_cast hnat
      rw [pow_succ', hdesc_n, hdesc_k]
      push_cast
      rw [mul_div_mul_comm]
      exact mul_le_mul hstep (ih hj'.le) (by positivity) (by positivity)
  have hkk := hprod k le_rfl
  have hdesc_eq : ((n.descFactorial k : ℕ) : ℝ) / ((k.descFactorial k : ℕ) : ℝ) =
    (n.choose k : ℝ) := by
    rw [Nat.descFactorial_self, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    field_simp
  rwa [hdesc_eq] at hkk

/-- **Lemma 3.4** (`global_rectangle.tex:259-261`, `lem:global-decay`, proved at
`global_hypercontractivity.tex:405-455`): if `|U| ≥ 10⁷ m`, `m ≥ 10 (w + 1)`, and `A ⊆ Ω^{U, m}`
is a global set of cardinality `|A| = 2^{-w} |Ω^{U, m}|`, then the normalized bipartition density
`f(x) = 2^{|U|} Pr[x | A] - 1` is `(w / 2, 0, 2)`-decaying. -/
theorem global_implies_decay {m : ℕ} {w : ℝ} {A : Finset (LabeledMatching U m)}
    (hnm : 10 ^ 7 * m ≤ Fintype.card U) (hmw : 10 * (w + 1) ≤ (m : ℝ))
    (hA : IsGlobal A) (hAne : A.Nonempty)
    (hAcard : (A.card : ℝ) = (2 : ℝ) ^ (-w) * (Fintype.card (LabeledMatching U m) : ℝ)) :
    IsDecaying (w / 2) 0 2 (fun x : U → Bool => (2 : ℝ) ^ Fintype.card U * condProb A x - 1) := by
  have hmn : 2 * m ≤ Fintype.card U := by omega
  have : Nonempty (LabeledMatching U m) := nonempty_labeledMatching_of_le U hmn
  set f : (U → Bool) → ℝ := fun x => (2 : ℝ) ^ Fintype.card U * condProb A x - 1
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hAne.card_pos
  have hOm_pos : (0 : ℝ) < (Fintype.card (LabeledMatching U m) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hw0 : 0 ≤ w := by
    by_contra hneg
    push Not at hneg
    have hgt1 : (1 : ℝ) < (2 : ℝ) ^ (-w) := Real.one_lt_rpow (by norm_num) (by linarith)
    have hle : (A.card : ℝ) ≤ (Fintype.card (LabeledMatching U m) : ℝ) := by
      exact_mod_cast Finset.card_le_univ A
    nlinarith
  -- Compute `f̂(S)` for any `S : Finset U` (Eq. 4.3 + `avg_chi_affineSubspace`)
  have hf_hat (S : Finset U) :
      Cslib.BitString.fourierCoeff f S =
        (if S = ∅ then 0
         else (A.card : ℝ)⁻¹ * ∑ y ∈ A, ∑ M ∈ perfectMatchings S, monomialEval M y) := by
    rw [Cslib.BitString.fourierCoeff]
    have h1 : 𝔼 x : U → Bool, f x * Cslib.BitString.chi ℝ S x =
        (𝔼 x : U → Bool, (2 : ℝ) ^ Fintype.card U * condProb A x * Cslib.BitString.chi ℝ S x) -
          (𝔼 x : U → Bool, Cslib.BitString.chi ℝ S x) := by
      simp only [f, sub_mul, one_mul, expect_sub_distrib]
    have hchi_avg : 𝔼 x : U → Bool, Cslib.BitString.chi ℝ S x = if S = ∅ then 1 else 0 := by
      rw [← Cslib.BitString.fourierCoeff_empty (Cslib.BitString.chi ℝ S)]
      exact Cslib.BitString.fourierCoeff_chi (ι := U) S ∅
    have hcond_avg :
        𝔼 x : U → Bool, (2 : ℝ) ^ Fintype.card U * condProb A x * Cslib.BitString.chi ℝ S x =
          (A.card : ℝ)⁻¹ * ∑ y ∈ A, ∑ M ∈ perfectMatchings S, monomialEval M y := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow,
        Nat.cast_ofNat]
      have hcancel : (∑ x : U → Bool, (2 : ℝ) ^ Fintype.card U * condProb A x *
            Cslib.BitString.chi ℝ S x) / (2 : ℝ) ^ Fintype.card U =
          ∑ x : U → Bool, condProb A x * Cslib.BitString.chi ℝ S x := by
        rw [Finset.sum_div]
        refine sum_congr rfl fun x _ => ?_
        rw [mul_assoc, mul_div_cancel_left₀ _ (by positivity)]
      rw [hcancel]
      simp_rw [condProb_eq, mul_assoc, ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun y _ => ?_
      have hflt : ∑ x : U → Bool,
            ((if x ∈ affineSubspace y.toFun then (1 : ℝ) else 0) /
              (affineSubspace y.toFun).card) * Cslib.BitString.chi ℝ S x =
          ((affineSubspace y.toFun).card : ℝ)⁻¹ *
            ∑ x ∈ affineSubspace y.toFun, Cslib.BitString.chi ℝ S x := by
        rw [← Finset.sum_filter_of_ne (p := fun x => x ∈ affineSubspace y.toFun) fun x _ hne => by
          by_contra hnot; apply hne; simp [hnot]]
        have hfeq : univ.filter (fun x : U → Bool => x ∈ affineSubspace y.toFun) =
            affineSubspace y.toFun := by ext; simp
        rw [hfeq, Finset.mul_sum]
        refine sum_congr rfl fun x hx => by simp [hx, div_eq_inv_mul]
      rw [hflt, avg_chi_affineSubspace y S]
    rw [h1, hcond_avg, hchi_avg]
    by_cases hS : S = ∅
    · subst hS
      simp only [↓reduceIte]
      have hpm0 : perfectMatchings (∅ : Finset U) = {∅} := by
        ext M; simp only [mem_perfectMatchings, mem_singleton]
        constructor
        · rintro ⟨_, hinc⟩
          ext e; simp only [notMem_empty, iff_false]
          intro heM
          have h2 := Finset.card_eq_two.mp (Sym2.card_toFinset_of_not_isDiag e.1 e.2)
          obtain ⟨u, _, _, hset⟩ := h2
          have hu : u ∈ e.1 := Sym2.mem_toFinset.mp (by rw [hset]; simp)
          have : u ∈ (∅ : Finset U) := hinc ▸ mem_incidentVertices.mpr ⟨e, heM, hu⟩
          exact notMem_empty u this
        · rintro rfl
          refine ⟨isMatching_empty, ?_⟩
          ext u; simp [mem_incidentVertices]
      simp only [hpm0, sum_singleton, monomialEval_apply, prod_empty, sum_const, nsmul_eq_mul,
        mul_one, inv_mul_cancel₀ hApos.ne', sub_self]
    · simp only [hS, ↓reduceIte, sub_zero]
  rw [isDecaying_iff]
  refine ⟨?_, ?_, ?_⟩
  · -- (1) `f̂(∅)^2 ≤ 0`
    rw [hf_hat ∅]; simp
  · -- (2) `f^{=2d-1} = 0` for all `d ≥ 1`
    intro d hd
    funext x
    rw [Cslib.BitString.levelPart]
    refine sum_eq_zero fun S hS => ?_
    have hcardS : S.card = 2 * d - 1 := (mem_filter.mp hS).2
    have hSne : S ≠ ∅ := by
      intro h; subst h; simp at hcardS; omega
    rw [hf_hat S]
    simp only [hSne, ↓reduceIte]
    have hpm_empty : perfectMatchings S = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro M hM
      rcases mem_perfectMatchings.mp hM with ⟨hMm, hinc⟩
      have := card_incidentVertices hMm
      rw [hinc, hcardS] at this
      omega
    simp [hpm_empty]
  · -- (3) `W^{2d}[f] ≤ 2^{-d} F(|U|, d, w/2)` for `1 ≤ d`, `2d ≤ |U|`
    intro d hd1 h2dn
    by_cases hdm : m < d
    · -- No perfect matching of size `d` can be contained in a matching of size `m < d`
      have hzero : Cslib.BitString.levelWeight (2 * d) f = 0 := by
        rw [Cslib.BitString.levelWeight]
        refine sum_eq_zero fun S hS => ?_
        have hcardS : S.card = 2 * d := (mem_filter.mp hS).2
        have hSne : S ≠ ∅ := by intro h; subst h; simp at hcardS; omega
        rw [hf_hat S]
        simp only [hSne, ↓reduceIte]
        have hterm0 : ∀ y ∈ A, ∑ M ∈ perfectMatchings S, monomialEval M y = 0 := by
          intro y _
          refine sum_eq_zero fun M hM => ?_
          have hMcard : M.card = d := by
            have := card_incidentVertices (mem_perfectMatchings.mp hM).1
            rw [(mem_perfectMatchings.mp hM).2, hcardS] at this; omega
          have hnot_sub : ¬(M ⊆ supp y.toFun) := by
            intro hsub
            have := card_le_card hsub
            rw [hMcard, y.card_supp] at this; omega
          rw [Finset.not_subset] at hnot_sub
          obtain ⟨e, heM, hen⟩ := hnot_sub
          have hz : y.toFun e = .zero := by by_contra h; exact hen (mem_supp.mpr h)
          rw [monomialEval_apply]
          exact prod_eq_zero heM (by simp [hz])
        rw [sum_eq_zero hterm0, mul_zero, zero_pow two_ne_zero]
      rw [hzero]
      refine mul_nonneg (by positivity) ?_
      by_cases hdw : (d : ℝ) ≤ w / 2
      · rw [decayBoundF_of_le hdw]; positivity
      · rw [decayBoundF_of_gt (not_le.mp hdw) (by omega)]; positivity
    have hdm' : d ≤ m := not_lt.mp hdm
    -- Set `φ = indicatorOf A` and relate `W^{2d}[f]` to `‖P_𝒞^{=d} φ‖₂²` (Eq. 4.4)
    let φ : LabeledMatching U m → ℝ := indicatorOf A
    have hφ1 : Cslib.lpNorm 1 φ = (2 : ℝ) ^ (-w) := by
      rw [Cslib.lpNorm_one]
      have hpt (y : LabeledMatching U m) : |φ y| = if y ∈ A then (1 : ℝ) else 0 := by
        by_cases hy : y ∈ A <;> simp [φ, indicatorOf_apply, hy]
      simp_rw [hpt]
      rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole, Finset.filter_mem_eq_inter,
        Finset.univ_inter, hAcard, mul_div_cancel_right₀ _ hOm_pos.ne']
    have hφ2 : Cslib.lpNorm 2 φ = (2 : ℝ) ^ (-(w / 2)) := by
      rw [Cslib.lpNorm_two]
      have hpt (y : LabeledMatching U m) : φ y ^ 2 = if y ∈ A then (1 : ℝ) else 0 := by
        by_cases hy : y ∈ A <;> simp [φ, indicatorOf_apply, hy]
      simp_rw [hpt]
      rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole, Finset.filter_mem_eq_inter,
        Finset.univ_inter, hAcard, mul_div_cancel_right₀ _ hOm_pos.ne', Real.sqrt_eq_rpow,
        ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    have hpsi_pos : 0 < psi (Fintype.card U) m d := psi_pos hdm' hmn
    -- Equation (4.4): `W^{2d}[f] ≤ 2^{2w} * C(m, d) / C(|U|, 2d) * ‖P_𝒞^{=d} φ‖₂²`
    have hW_le : Cslib.BitString.levelWeight (2 * d) f ≤
        (2 : ℝ) ^ (2 * w) * ((m.choose d : ℝ) / (((Fintype.card U).choose (2 * d) : ℕ) : ℝ)) *
          Cslib.lpNorm 2 (levelProj d φ) ^ 2 := by
      have hS_bd (S : Finset U) (hS : S.card = 2 * d) :
          Cslib.BitString.fourierCoeff f S ^ 2 ≤
            (2 : ℝ) ^ (2 * w) * ((m.choose d : ℝ) / (((Fintype.card U).choose (2 * d) : ℕ) : ℝ)) *
              ∑ M ∈ perfectMatchings S, innerProd φ (matchingChar M) ^ 2 := by
        have hSne : S ≠ ∅ := by intro h; subst h; simp at hS; omega
        rw [hf_hat S]
        simp only [hSne, ↓reduceIte]
        have hsum_eq : (A.card : ℝ)⁻¹ * ∑ y ∈ A, ∑ M ∈ perfectMatchings S, monomialEval M y =
            (2 : ℝ) ^ w * (psi (Fintype.card U) m d) ^ (1 / 2 : ℝ) *
              ∑ M ∈ perfectMatchings S, innerProd φ (matchingChar M) := by
          rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
          refine sum_congr rfl fun M hM => ?_
          have hMcard : M.card = d := by
            have := card_incidentVertices (mem_perfectMatchings.mp hM).1
            rw [(mem_perfectMatchings.mp hM).2, hS] at this; omega
          have hin : innerProd φ (matchingChar M) =
              (Fintype.card (LabeledMatching U m) : ℝ)⁻¹ *
                (psi (Fintype.card U) m d) ^ (-(1 / 2 : ℝ)) * ∑ y ∈ A, monomialEval M y := by
            rw [innerProd_eq, Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
            have hflt : ∑ y : LabeledMatching U m, φ y * matchingChar M y =
                ∑ y ∈ A, (psi (Fintype.card U) m d) ^ (-(1 / 2 : ℝ)) * monomialEval M y := by
              rw [← Finset.sum_filter_of_ne (p := fun y => y ∈ A) fun y _ hne => by
                by_contra hnot; apply hne; simp [φ, indicatorOf_apply, hnot]]
              have hfeq : univ.filter (fun y : LabeledMatching U m => y ∈ A) = A := by ext; simp
              rw [hfeq]
              refine sum_congr rfl fun y hy => by
                simp only [φ, indicatorOf_apply, hy, ↓reduceIte, one_mul, matchingChar_apply,
                  hMcard]
            rw [hflt, ← Finset.mul_sum]; ring
          rw [hin, hAcard]
          have h2w : ((2 : ℝ) ^ (-w))⁻¹ = (2 : ℝ) ^ w := by
            rw [Real.rpow_neg (by norm_num), inv_inv]
          have hpsic : (psi (Fintype.card U) m d) ^ (1 / 2 : ℝ) *
              (psi (Fintype.card U) m d) ^ (-(1 / 2 : ℝ)) = 1 := by
            rw [← Real.rpow_add hpsi_pos]; norm_num
          rw [mul_inv, h2w]
          calc (2 : ℝ) ^ w * (Fintype.card (LabeledMatching U m) : ℝ)⁻¹ * ∑ y ∈ A, monomialEval M y
              = (2 : ℝ) ^ w * ((psi (Fintype.card U) m d) ^ (1 / 2 : ℝ) *
                  (psi (Fintype.card U) m d) ^ (-(1 / 2 : ℝ))) *
                  ((Fintype.card (LabeledMatching U m) : ℝ)⁻¹ * ∑ y ∈ A, monomialEval M y) := by
                rw [hpsic, mul_one]; ring
            _ = _ := by ring
        rw [hsum_eq, mul_pow, mul_pow]
        have hcs : (∑ M ∈ perfectMatchings S, innerProd φ (matchingChar M)) ^ 2 ≤
            ((perfectMatchings S).card : ℝ) *
              ∑ M ∈ perfectMatchings S, innerProd φ (matchingChar M) ^ 2 := by
          have h := Finset.sum_mul_sq_le_sq_mul_sq (perfectMatchings S)
            (fun _ => (1 : ℝ)) (fun M => innerProd φ (matchingChar M))
          simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] using h
        have h2w2 : ((2 : ℝ) ^ w) ^ 2 = (2 : ℝ) ^ (2 * w) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ w) 2, ← Real.rpow_mul (by norm_num)]; congr 1; ring
        have hpsi2 : ((psi (Fintype.card U) m d) ^ (1 / 2 : ℝ)) ^ 2 = psi (Fintype.card U) m d := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpsi_pos.le]; norm_num
        rw [h2w2, hpsi2]
        have hpm_psi : psi (Fintype.card U) m d * ((perfectMatchings S).card : ℝ) =
            (m.choose d : ℝ) / (((Fintype.card U).choose (2 * d) : ℕ) : ℝ) := by
          rw [card_perfectMatchings_eq hS]
          exact psi_mul_card_perfectMatchings hdm' hmn
        calc (2 : ℝ) ^ (2 * w) * psi (Fintype.card U) m d *
              (∑ M ∈ perfectMatchings S, innerProd φ (matchingChar M)) ^ 2
            ≤ (2 : ℝ) ^ (2 * w) * psi (Fintype.card U) m d *
                (((perfectMatchings S).card : ℝ) *
                  ∑ M ∈ perfectMatchings S, innerProd φ (matchingChar M) ^ 2) :=
              mul_le_mul_of_nonneg_left hcs (by positivity)
          _ = (2 : ℝ) ^ (2 * w) * (psi (Fintype.card U) m d * ((perfectMatchings S).card : ℝ)) *
                ∑ M ∈ perfectMatchings S, innerProd φ (matchingChar M) ^ 2 := by ring
          _ = _ := by rw [hpm_psi]
      rw [Cslib.BitString.levelWeight, Cslib.lpNorm_two_sq, expect_sq_levelProj hdm' hmn]
      calc ∑ S ∈ univ.filter (fun S : Finset U => S.card =
        2 * d), Cslib.BitString.fourierCoeff f S ^ 2
          ≤ ∑ S ∈ univ.filter (fun S : Finset U => S.card = 2 * d),
              (2 : ℝ) ^ (2 * w) * ((m.choose d : ℝ) / (((Fintype.card U).choose (2 * d) : ℕ) : ℝ)) *
                ∑ M ∈ perfectMatchings S, innerProd φ (matchingChar M) ^ 2 :=
            sum_le_sum fun S hS => hS_bd S (mem_filter.mp hS).2
        _ = (2 : ℝ) ^ (2 * w) * ((m.choose d : ℝ) / (((Fintype.card U).choose (2 * d) : ℕ) : ℝ)) *
              ∑ S ∈ univ.filter (fun S : Finset U => S.card = 2 * d),
                ∑ M ∈ perfectMatchings S, innerProd φ (matchingChar M) ^ 2 :=
            (Finset.mul_sum _ _ _).symm
        _ = (2 : ℝ) ^ (2 * w) * ((m.choose d : ℝ) / (((Fintype.card U).choose (2 * d) : ℕ) : ℝ)) *
              ∑ M ∈ matchings U d, innerProd φ (matchingChar M) ^ 2 := by
            congr 1
            rw [Finset.sum_sigma']
            refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
            · rintro ⟨S, M⟩ hp
              rcases mem_sigma.mp hp with ⟨hS, hM⟩
              rcases mem_perfectMatchings.mp hM with ⟨hMm, hinc⟩
              rw [mem_matchings]
              exact ⟨hMm, by have :=
                card_incidentVertices hMm; rw [hinc, (mem_filter.mp hS).2] at this; omega⟩
            · rintro ⟨S₁, M₁⟩ h₁ ⟨S₂, M₂⟩ h₂ hEq
              dsimp only at hEq
              subst hEq
              have hS1 := (mem_perfectMatchings.mp (mem_sigma.mp h₁).2).2
              have hS2 := (mem_perfectMatchings.mp (mem_sigma.mp h₂).2).2
              exact Sigma.ext (hS1.symm.trans hS2) (heq_of_eq rfl)
            · intro M hM
              refine ⟨⟨incidentVertices M, M⟩, mem_sigma.mpr ⟨?_, ?_⟩, rfl⟩
              · rw [mem_filter]
                exact ⟨mem_univ _, by rw [card_incidentVertices (mem_matchings.mp hM).1,
                  (mem_matchings.mp hM).2]⟩
              · exact mem_perfectMatchings.mpr ⟨(mem_matchings.mp hM).1, rfl⟩
            · intro _ _; rfl
    -- Bound binomial ratio `C(m, d) / C(n, 2d) ≤ (12 m d / n^2)^d`
    have hbinom_le : (m.choose d : ℝ) / (((Fintype.card U).choose (2 * d) : ℕ) : ℝ) ≤
        ((12 * (m : ℝ) * (d : ℝ)) / ((Fintype.card U : ℝ) ^ 2)) ^ d := by
      have hn_pos : (0 : ℝ) < (Fintype.card U : ℝ) := by
        have : 1 ≤ m := hd1.trans hdm'
        exact_mod_cast (show 0 < Fintype.card U by omega)
      have hnum := choose_le_three_div_pow m d hd1
      have hden := pow_div_le_choose (Fintype.card U) (2 * d) (by omega) h2dn
      have hden_pos : (0 : ℝ) < (((Fintype.card U).choose (2 * d) : ℕ) : ℝ) :=
        lt_of_lt_of_le (by positivity) hden
      calc (m.choose d : ℝ) / (((Fintype.card U).choose (2 * d) : ℕ) : ℝ)
          ≤ (3 * (m : ℝ) / (d : ℝ)) ^ d / (((Fintype.card U : ℝ) / ((2 * d : ℕ) : ℝ)) ^ (2 * d)) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = ((12 * (m : ℝ) * (d : ℝ)) / ((Fintype.card U : ℝ) ^ 2)) ^ d := by
            rw [show 2 * d = 2 * d from rfl, pow_mul, ← div_pow]
            congr 1
            push_cast; field_simp; ring
    -- Split into `d ≤ w/2` (Theorem 4.12) and `d > w/2` (Bessel)
    have hn_pos : (0 : ℝ) < (Fintype.card U : ℝ) := by
      have : 1 ≤ m := hd1.trans hdm'
      exact_mod_cast (show 0 < Fintype.card U by omega)
    have hmn_ratio : (m : ℝ) / (Fintype.card U : ℝ) ≤ 10 ^ (-(7 : ℤ)) := by
      rw [div_le_iff₀ hn_pos]
      have hnmR : (10 ^ 7 : ℝ) * (m : ℝ) ≤ (Fintype.card U : ℝ) := by exact_mod_cast hnm
      norm_num; linarith
    by_cases hdw : (d : ℝ) ≤ w / 2
    · rw [decayBoundF_of_le hdw]
      have hglob1 : IsDerivGlobal 2 ((2 : ℝ) ^ (-w)) d 1 φ := by
        rw [isDerivGlobal_iff]
        have h := isDerivGlobal_iff.mp (connecting_two_globalness hA hmn (p := 1) le_rfl)
        intro S hS hSd hSm
        have h' : Cslib.lpNorm 1 (discreteDeriv hS hSm φ) ≤
            ((2 : ℝ) ^ (1 : ℝ)⁻¹) ^ S.card * Cslib.lpNorm 1 φ := h S hS hSm hSm
        simpa only [inv_one, Real.rpow_one, hφ1] using h'
      have hglob2 : IsDerivGlobal 2 ((2 : ℝ) ^ (-(w / 2))) d 2 φ := by
        rw [isDerivGlobal_iff]
        have h := isDerivGlobal_iff.mp (connecting_two_globalness hA hmn (p := 2) (by norm_num))
        intro S hS hSd hSm
        have h' := h S hS hSm hSm
        have h2le : (2 : ℝ) ^ (2 : ℝ)⁻¹ ≤ 2 := by
          calc (2 : ℝ) ^ (2 : ℝ)⁻¹ ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
        calc Cslib.lpNorm 2 (discreteDeriv hS hSm φ)
            ≤ ((2 : ℝ) ^ (2 : ℝ)⁻¹) ^ S.card * Cslib.lpNorm 2 φ := h'
          _ ≤ (2 : ℝ) ^ S.card * (2 : ℝ) ^ (-(w / 2)) := by
              rw [hφ2]
              exact mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (by positivity) h2le _) (by positivity)
      have hlog_eq : Real.logb 2 ((2 : ℝ) ^ (-(w / 2)) / (2 : ℝ) ^ (-w)) = w / 2 := by
        rw [← Real.rpow_sub (by norm_num), show -(w / 2) - -w = w / 2 by ring,
          Real.logb_rpow (by norm_num) (by norm_num)]
      have hmd10 : 10 * (d + 1) ≤ m := by
        have h1 : (10 * (d + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by push_cast; linarith
        exact_mod_cast h1
      have hnm10 : 10 * m ≤ Fintype.card U := by omega
      have hlv := projected_level_d_inequality d hnm10 hmd10
        (by positivity) (by positivity) (by rwa [hlog_eq]) (by norm_num) hglob1 hglob2
      rw [hlog_eq] at hlv
      have h2w_cancel : (2 : ℝ) ^ (2 * w) * ((2 : ℝ) ^ (-w)) ^ 2 = 1 := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-w)) 2, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_add (by norm_num)]
        push_cast
        have : 2 * w + -w * 2 = 0 := by ring
        rw [this, Real.rpow_zero]
      calc Cslib.BitString.levelWeight (2 * d) f
          ≤ (2 : ℝ) ^ (2 * w) * ((m.choose d : ℝ) / (((Fintype.card U).choose (2 * d) : ℕ) : ℝ)) *
              Cslib.lpNorm 2 (levelProj d φ) ^ 2 := hW_le
        _ ≤ (2 : ℝ) ^ (2 * w) * (((12 * (m : ℝ) * (d : ℝ)) / ((Fintype.card U : ℝ) ^ 2)) ^ d) *
              (((2 : ℝ) ^ (-w)) ^ 2 * ((10 ^ 5 * 2 ^ 2 * (w / 2)) / (d : ℝ)) ^ d) := by
            refine mul_le_mul ?_ hlv (sq_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_left hbinom_le (by positivity)
        _ = ((2 : ℝ) ^ (2 * w) * ((2 : ℝ) ^ (-w)) ^ 2) *
              (((12 * (m : ℝ) * (d : ℝ)) / ((Fintype.card U : ℝ) ^ 2)) *
                ((10 ^ 5 * 2 ^ 2 * (w / 2)) / (d : ℝ))) ^ d := by
            rw [mul_pow]; ring
        _ = (24 * 10 ^ 5 * ((m : ℝ) / (Fintype.card U : ℝ)) * (w / (Fintype.card U : ℝ))) ^ d := by
            rw [h2w_cancel, one_mul]; congr 1; field_simp; ring
        _ ≤ (2⁻¹ * (w / 2 / (Fintype.card U : ℝ))) ^ d := by
            refine pow_le_pow_left₀ (by positivity) ?_ d
            have h1 : 24 * 10 ^ 5 * ((m : ℝ) / (Fintype.card U : ℝ)) ≤ 1 / 4 := by
              have : (10 : ℝ) ^ (-(7 : ℤ)) = 1 / 10 ^ 7 := by norm_num
              linarith [hmn_ratio]
            have hw_nonneg : 0 ≤ w / (Fintype.card U : ℝ) := by positivity
            have h2 : 2⁻¹ * (w / 2 / (Fintype.card U : ℝ)) =
              (1 / 4) * (w / (Fintype.card U : ℝ)) := by
              ring
            rw [h2]
            exact mul_le_mul_of_nonneg_right h1 hw_nonneg
        _ = (2 : ℝ)⁻¹ ^ d * (w / 2 / (Fintype.card U : ℝ)) ^ d := mul_pow _ _ _
    · -- High-degree case `d > w/2`
      push Not at hdw
      rw [decayBoundF_of_gt hdw (by omega)]
      have hbessel : Cslib.lpNorm 2 (levelProj d φ) ^ 2 ≤ (2 : ℝ) ^ (-w) := by
        have hle := expect_sq_levelProj_le hdm' hmn φ
        rw [← Cslib.lpNorm_two_sq (levelProj d φ), ← Cslib.lpNorm_two_sq φ, hφ2] at hle
        have hpow : ((2 : ℝ) ^ (-(w / 2))) ^ (2 : ℕ) = (2 : ℝ) ^ (-w) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(w / 2))) 2, ← Real.rpow_mul (by norm_num)]
          congr 1; push_cast; ring
        exact hle.trans_eq hpow
      have h2w_half : (2 : ℝ) ^ (2 * w) * (2 : ℝ) ^ (-w) = (2 : ℝ) ^ (2 * (w / 2)) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      calc Cslib.BitString.levelWeight (2 * d) f
          ≤ (2 : ℝ) ^ (2 * w) * ((m.choose d : ℝ) / (((Fintype.card U).choose (2 * d) : ℕ) : ℝ)) *
              Cslib.lpNorm 2 (levelProj d φ) ^ 2 := hW_le
        _ ≤ (2 : ℝ) ^ (2 * w) * (((12 * (m : ℝ) * (d : ℝ)) / ((Fintype.card U : ℝ) ^ 2)) ^ d) *
              (2 : ℝ) ^ (-w) := by
            refine mul_le_mul ?_ hbessel (sq_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_left hbinom_le (by positivity)
        _ = (12 * ((m : ℝ) / (Fintype.card U : ℝ)) * ((d : ℝ) / (Fintype.card U : ℝ))) ^ d *
              (2 : ℝ) ^ (2 * (w / 2)) := by
            rw [mul_right_comm, h2w_half, mul_comm _ ((2 : ℝ) ^ _)]
            congr 2; field_simp
        _ ≤ (2⁻¹ * ((d : ℝ) / (4 * (Fintype.card U : ℝ)))) ^ d * (2 : ℝ) ^ (2 * (w / 2)) := by
            refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ d)
              (by positivity)
            have h1 : 12 * ((m : ℝ) / (Fintype.card U : ℝ)) ≤ 1 / 8 := by
              have : (10 : ℝ) ^ (-(7 : ℤ)) = 1 / 10 ^ 7 := by norm_num
              linarith [hmn_ratio]
            have h2 : 2⁻¹ * ((d : ℝ) / (4 * (Fintype.card U : ℝ))) =
                (1 / 8) * ((d : ℝ) / (Fintype.card U : ℝ)) := by ring
            rw [h2]
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (2 : ℝ)⁻¹ ^ d * (((d : ℝ) / (4 * (Fintype.card U : ℝ))) ^ d * (2 : ℝ) ^ (2 * (w / 2)))
          := by
            rw [mul_pow, mul_assoc]

end GlobalImpliesDecay

end Papers.arxiv_2503_23404
