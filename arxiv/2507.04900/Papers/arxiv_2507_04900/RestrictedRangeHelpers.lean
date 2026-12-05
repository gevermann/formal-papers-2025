module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emrah Korkmaz and Hayrullah Ayık,
   "Combinatorial results for zero-divisors regarding right zero elements of order-preserving
   transformations", arXiv:2507.04900, https://arxiv.org/abs/2507.04900. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04900.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Papers.arxiv_2507_04900.IntervalOrderPreserving

/-!
# Restricted-Range Semigroup Helpers: Lower Bound and Fiber-Splitting Machinery

Top-image uniqueness, top-layer binomial count $\binom{n - 1}{r - 1}$, captive-element lower
bound, retraction maps, and fiber-splitting constructions for the restricted-range transformation
semigroup $\mathcal{O}_n(Y)$ under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2507.04900».topRestrictedSet`,
  `Papers.«arxiv-2507.04900».le_ncard_of_isGeneratingSet_restrictedRange`,
  `Papers.«arxiv-2507.04900».isGeneratingSet_of_layer_pred`,
  `Papers.«arxiv-2507.04900».relabelRestricted`,
  `Papers.«arxiv-2507.04900».StepRestricted`,
  `Papers.«arxiv-2507.04900».rightFree_top_exists`,
  `Papers.«arxiv-2507.04900».leftFree_top_exists`

## Source correspondence

- Section 3, Theorem 5 (`\label{t5}`, lines 259–263): internal restricted-range rank lower bound,
  top-layer counting, and $(r - 1)$-layer reduction lemmas consumed by
  `Papers/arxiv-2507.04900/RestrictedRange.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2507_04900

/-! ### 3. Rank of Restricted-Range Semigroups $\mathcal{O}_n(Y)$ -/

/-- The top image-cardinality layer $\{\alpha \in \mathcal{O}_n(Y) : \mathrm{Im}(\alpha) = Y\}$. -/
def topRestrictedSet {n : ℕ} (Y : Set (Chain n)) : Set (restrictedRangeSubsemigroup Y) :=
  {α | imSet α.1 = Y}

lemma topRestrictedSet_def {n : ℕ} (Y : Set (Chain n)) :
    topRestrictedSet Y = {α | imSet α.1 = Y} := rfl

@[simp, grind =] lemma mem_topRestrictedSet_iff {n : ℕ} {Y : Set (Chain n)}
    {α : restrictedRangeSubsemigroup Y} :
    α ∈ topRestrictedSet Y ↔ imSet α.1 = Y := Iff.rfl

private lemma mono_surjective_fin_eq_id {m : ℕ} {g : Fin m → Fin m} (hmono : Monotone g)
    (hsurj : Function.Surjective g) : ∀ i : Fin m, g i = i := by
  have hstrict : StrictMono g :=
    hmono.strictMono_of_injective (Finite.surjective_iff_bijective.mp hsurj).1
  have hge : ∀ (v : ℕ) (i : Fin m), i.1 = v → i ≤ g i := fun v ↦
    Nat.strong_induction_on v fun v ih i hi ↦ by
      subst hi; by_contra! hlt; exact not_lt_of_ge (ih (g i).1 hlt (g i) rfl) (hstrict hlt)
  have hle : ∀ (d : ℕ) (i : Fin m), m - 1 - i.1 = d → g i ≤ i := fun d ↦
    Nat.strong_induction_on d fun d ih i hd ↦ by
      subst hd; by_contra! hlt
      have hd' : m - 1 - (g i).1 < m - 1 - i.1 := by
        have := (g i).2; change i.1 < (g i).1 at hlt; omega
      exact not_lt_of_ge (ih _ hd' (g i) rfl) (hstrict hlt)
  exact fun i ↦ le_antisymm (hle _ i rfl) (hge _ i rfl)

private lemma topRestrictedSet_subset_of_isGeneratingSet {n : ℕ} {Y : Set (Chain n)}
    {B : Set (restrictedRangeSubsemigroup Y)} (hB : IsGeneratingSet B) :
    topRestrictedSet Y ⊆ B := by
  classical
  intro τ hτ
  obtain ⟨a, l, haB, _, hfold⟩ :=
    mem_closure_iff_exists_list.mp ((isGeneratingSet_iff_forall_mem.mp hB) τ)
  have hmul_aux : ∀ (m : List (restrictedRangeSubsemigroup Y))
      (x : restrictedRangeSubsemigroup Y),
      ∃ b : OrderPreservingChain n, (m.foldl (· * ·) x).1 = x.1 * b := by
    intro m; induction m with
    | nil => intro x; exact ⟨1, (mul_one x.1).symm⟩
    | cons hd tl ih =>
      intro x; obtain ⟨b, hb⟩ := ih (x * hd)
      exact ⟨hd.1 * b, hb.trans (mul_assoc x.1 hd.1 b)⟩
  obtain ⟨b, hb_aux⟩ := hmul_aux l a
  have hb : τ.1 = a.1 * b := (congrArg Subtype.val hfold).symm.trans hb_aux
  have hY_eq : (b.1.unop : Chain n → Chain n) '' imSet a.1 = Y := by
    rw [← imSet_mul, ← hb]; exact hτ
  have ha_im : imSet a.1 = Y := Set.eq_of_subset_of_ncard_le a.2
    (by have hc := Set.ncard_image_le (f := (b.1.unop : Chain n → Chain n))
          (Set.toFinite (imSet a.1)); rwa [hY_eq] at hc) (Set.toFinite Y)
  have hbY : (b.1.unop : Chain n → Chain n) '' Y = Y := by
    conv_lhs => rw [← ha_im]
    exact hY_eq
  let eY : Fin Y.ncard ≃o Y := Fintype.orderIsoFinOfCardEq Y
    (by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq])
  let g : Fin Y.ncard → Fin Y.ncard := fun i ↦
    eY.symm ⟨b.1.unop (eY i).1, Set.Subset.trans (by rw [hbY]) Set.Subset.rfl
      (Set.mem_image_of_mem (b.1.unop : Chain n → Chain n) (eY i).2)⟩
  have hg_mono : Monotone g := fun _ _ hij ↦ eY.symm.monotone (apply_mono b (eY.monotone hij))
  have hg_surj : Function.Surjective g := fun j ↦ by
    have hj_mem : (eY j).1 ∈ (b.1.unop : Chain n → Chain n) '' Y := by
      rw [hbY]; exact (eY j).2
    obtain ⟨u, huY, hu_eq⟩ := hj_mem
    exact ⟨eY.symm ⟨u, huY⟩, by
      dsimp only [g]; simp only [OrderIso.apply_symm_apply]
      exact (congrArg eY.symm (Subtype.ext hu_eq)).trans (eY.symm_apply_apply j)⟩
  have hg_id := mono_surjective_fin_eq_id hg_mono hg_surj
  have hb_on_Y : ∀ y ∈ Y, b.1.unop y = y := fun y hy ↦ by
    simpa only [g, OrderIso.apply_symm_apply] using
      congrArg (fun k ↦ (eY k).1) (hg_id (eY.symm ⟨y, hy⟩))
  have hτ_eq : τ = a := Subtype.ext (orderPreservingChain_ext fun x ↦ by
    rw [hb, mul_apply_chain, hb_on_Y _ (a.2 (apply_mem_imSet a.1 x))])
  exact hτ_eq ▸ haB

lemma ncard_topRestrictedSet {n : ℕ} {Y : Set (Chain n)}
    (hr1 : 1 ≤ Y.ncard) (hrn : Y.ncard ≤ n) :
    (topRestrictedSet Y).ncard = (n - 1).choose (Y.ncard - 1) := by
  classical
  have hn1 : 1 ≤ n := hr1.trans hrn
  let r := Y.ncard
  let eY : Fin r ≃o Y := Fintype.orderIsoFinOfCardEq Y
    (by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq])
  let P := {S : Finset (Fin (n - 1)) // S ∈ Finset.powersetCard (r - 1) Finset.univ}
  let buildFun : P → Chain n → Chain n := fun S x ↦
    (eY ⟨(S.1.filter fun j : Fin (n - 1) ↦ j.1 + 1 < x.1).card, by
      have := Finset.card_filter_le S.1 (fun j : Fin (n - 1) ↦ j.1 + 1 < x.1)
      have := (Finset.mem_powersetCard.mp S.2).2; omega⟩).1
  have hbuild_mono : ∀ S : P, Monotone (buildFun S) := fun S x y hxy ↦
    eY.monotone (Finset.card_le_card fun j hj ↦ by
      simp only [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, lt_of_lt_of_le hj.2 hxy⟩)
  have hstep_card : ∀ (S : Finset (Fin (n - 1))) (j : Fin (n - 1)),
      (S.filter fun k : Fin (n - 1) ↦ k.1 + 1 < j.1 + 2).card =
        (S.filter fun k : Fin (n - 1) ↦ k.1 + 1 < j.1 + 1).card + if j ∈ S then 1 else 0 := by
    intro S j; by_cases hj : j ∈ S
    · have heq : (S.filter fun k : Fin (n - 1) ↦ k.1 + 1 < j.1 + 2) =
          insert j (S.filter fun k : Fin (n - 1) ↦ k.1 + 1 < j.1 + 1) := by
        ext k; simp only [Finset.mem_insert, Finset.mem_filter]
        refine ⟨fun ⟨hkS, hlt⟩ ↦ ?_, ?_⟩
        · rcases eq_or_lt_of_le (show k.1 ≤ j.1 by omega) with h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr ⟨hkS, by omega⟩
        · rintro (rfl | ⟨hkS, hlt⟩) <;> exact ⟨by assumption, by omega⟩
      rw [heq, Finset.card_insert_of_notMem (by simp), ite_eq_left hj]
    · have heq : (S.filter fun k : Fin (n - 1) ↦ k.1 + 1 < j.1 + 2) =
          (S.filter fun k : Fin (n - 1) ↦ k.1 + 1 < j.1 + 1) := by
        ext k; simp only [Finset.mem_filter]
        refine ⟨fun ⟨hkS, _⟩ ↦ ⟨hkS, ?_⟩, fun ⟨hkS, _⟩ ↦ ⟨hkS, by omega⟩⟩
        rcases eq_or_lt_of_le (show k.1 ≤ j.1 by omega) with h | h
        · exact False.elim (hj (Fin.ext h ▸ hkS))
        · omega
      rw [heq, ite_eq_right hj, add_zero]
  have hbuild_im : ∀ S : P, imSet (mkOrderPreserving (buildFun S) (hbuild_mono S)) = Y := by
    intro S; ext y; rw [mem_imSet_iff]
    refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ (eY _).2, fun hy ↦ ?_⟩
    let target := eY.symm ⟨y, hy⟩
    have hhit : ∀ m < r, ∃ x : Chain n,
        (S.1.filter fun j : Fin (n - 1) ↦ j.1 + 1 < x.1).card = m := by
      intro m; induction m with
      | zero =>
        intro _; refine ⟨firstElem hn1, ?_⟩
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro j _; rw [coe_firstElem]; omega
      | succ m ih =>
        intro hmr; obtain ⟨x, hx⟩ := ih (by omega)
        have hlast_card : (S.1.filter fun j : Fin (n - 1) ↦ j.1 + 1 < n).card = r - 1 := by
          rw [Finset.filter_eq_self.mpr fun j _ ↦ by omega, (Finset.mem_powersetCard.mp S.2).2]
        by_contra! hmiss
        have hle_m : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n), x.1 ≤ k →
            (S.1.filter fun j : Fin (n - 1) ↦ j.1 + 1 < k).card ≤ m := by
          intro k; induction k with
          | zero => intro hk1; omega
          | succ q ihq =>
            intro hk1 hkn hxk
            rcases eq_or_lt_of_le hxk with heq_x | hlt_x
            · rw [← heq_x, hx]
            · have hq_pos : 1 ≤ q := by have := x.2.1; omega
              have hprev := ihq hq_pos (by omega) (by omega)
              have hstep := hstep_card S.1 ⟨q - 1, by omega⟩
              dsimp only at hstep
              rw [show q - 1 + 1 = q by omega, show q - 1 + 2 = q + 1 by omega] at hstep
              have hne := hmiss (chainElem (q + 1) hk1 hkn)
              rw [coe_chainElem] at hne; split_ifs at hstep <;> omega
        have hfin_le := hle_m n hn1 le_rfl x.2.2; omega
    obtain ⟨x, hx⟩ := hhit target.1 target.2
    refine ⟨x, ?_⟩; rw [mkOrderPreserving_apply]; dsimp only [buildFun]
    rw [show (⟨(S.1.filter fun j : Fin (n - 1) ↦ j.1 + 1 < x.1).card, _⟩ : Fin r) = target from
      Fin.ext hx, OrderIso.apply_symm_apply]
  let φ : P → topRestrictedSet Y := fun S ↦
    ⟨⟨mkOrderPreserving (buildFun S) (hbuild_mono S), (hbuild_im S).le⟩, hbuild_im S⟩
  have hφ_inj : Function.Injective φ := fun S₁ S₂ hφ ↦ by
    refine Subtype.ext (Finset.ext fun j ↦ ?_)
    have hidx : ∀ (S : P) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n),
        (eY.symm ⟨(φ S).1.1.1.unop (chainElem k hk1 hkn),
          (φ S).1.2 (apply_mem_imSet _ _)⟩).1 =
          (S.1.filter fun j : Fin (n - 1) ↦ j.1 + 1 < k).card := fun S k hk1 hkn ↦ by
      have hsub : (⟨(φ S).1.1.1.unop (chainElem k hk1 hkn),
          (φ S).1.2 (apply_mem_imSet _ _)⟩ : Y) =
          eY ⟨(S.1.filter fun j : Fin (n - 1) ↦ j.1 + 1 < k).card, by
            have := Finset.card_filter_le S.1 (fun j : Fin (n - 1) ↦ j.1 + 1 < k)
            have := (Finset.mem_powersetCard.mp S.2).2; omega⟩ := Subtype.ext rfl
      rw [hsub, OrderIso.symm_apply_apply]
    have hcard_eq_of : ∀ (q : ℕ) (hq1 : 1 ≤ q) (hqn : q ≤ n),
        (S₁.1.filter fun k : Fin (n - 1) ↦ k.1 + 1 < q).card =
          (S₂.1.filter fun k : Fin (n - 1) ↦ k.1 + 1 < q).card := fun q hq1 hqn ↦ by
      rw [← hidx S₁ q hq1 hqn, ← hidx S₂ q hq1 hqn, hφ]
    have h1 := hcard_eq_of (j.1 + 1) (by omega) (by omega)
    have h2 := hcard_eq_of (j.1 + 2) (by omega) (by omega)
    have hs1 := hstep_card S₁.1 j; have hs2 := hstep_card S₂.1 j
    refine ⟨fun hj1 ↦ ?_, fun hj2 ↦ ?_⟩
    · by_contra hj2; rw [ite_eq_left hj1] at hs1; rw [ite_eq_right hj2] at hs2; omega
    · by_contra hj1; rw [ite_eq_right hj1] at hs1; rw [ite_eq_left hj2] at hs2; omega
  have hφ_surj : Function.Surjective φ := fun ⟨α, hα⟩ ↦ by
    let idx : Chain n → Fin r := fun x ↦ eY.symm ⟨α.1.1.unop x, α.2 (apply_mem_imSet α.1 x)⟩
    have hidx_mono : Monotone idx := fun _ _ hxy ↦ eY.symm.monotone (apply_mono α.1 hxy)
    have hidx_surj : Function.Surjective idx := fun t ↦ by
      have ht : (eY t).1 ∈ imSet α.1 := by rw [hα]; exact (eY t).2
      obtain ⟨x, hx⟩ := mem_imSet_iff.mp ht
      refine ⟨x, ?_⟩; dsimp only [idx]
      exact (congrArg eY.symm (Subtype.ext hx)).trans (eY.symm_apply_apply t)
    have hidx_first : (idx (firstElem hn1)).1 = 0 := by
      obtain ⟨x₀, hx₀⟩ := hidx_surj ⟨0, hr1⟩
      have hle0 : (idx (firstElem hn1)).1 ≤ (idx x₀).1 := hidx_mono (firstElem_le hn1 x₀)
      rw [hx₀] at hle0; dsimp at hle0; omega
    have hidx_last : (idx (lastElem hn1)).1 = r - 1 := by
      obtain ⟨x₁, hx₁⟩ := hidx_surj ⟨r - 1, by omega⟩
      have hle1 : (idx x₁).1 ≤ (idx (lastElem hn1)).1 := hidx_mono (le_lastElem hn1 x₁)
      have hlt1 := (idx (lastElem hn1)).2
      rw [hx₁] at hle1; dsimp at hle1; omega
    have hidx_step : ∀ j : Fin (n - 1),
        (idx (chainElem (j.1 + 2) (by omega) (by omega))).1 ≤
          (idx (chainElem (j.1 + 1) (by omega) (by omega))).1 + 1 := fun j ↦ by
      by_contra! hgt
      obtain ⟨x, hx⟩ := hidx_surj ⟨(idx (chainElem (j.1 + 1) (by omega) (by omega))).1 + 1, by
        have := (idx (chainElem (j.1 + 2) (by omega) (by omega))).2; omega⟩
      by_cases hxj : x.1 ≤ j.1 + 1
      · have hle : (idx x).1 ≤ (idx (chainElem (j.1 + 1) (by omega) (by omega))).1 :=
          hidx_mono hxj
        rw [hx] at hle; dsimp at hle; omega
      · have hle : (idx (chainElem (j.1 + 2) (by omega) (by omega))).1 ≤ (idx x).1 :=
          hidx_mono (by change j.1 + 2 ≤ x.1; omega)
        rw [hx] at hle; dsimp at hle; omega
    let S : Finset (Fin (n - 1)) := Finset.univ.filter fun j : Fin (n - 1) ↦
      idx (chainElem (j.1 + 1) (by omega) (by omega)) <
        idx (chainElem (j.1 + 2) (by omega) (by omega))
    have hcard_eq : ∀ (q : ℕ) (hq1 : 1 ≤ q) (hqn : q ≤ n),
        (idx (chainElem q hq1 hqn)).1 = (S.filter fun k : Fin (n - 1) ↦ k.1 + 1 < q).card := by
      intro q; induction q with
      | zero => intro hq1; omega
      | succ m ihm =>
        intro hk1 hkn
        rcases eq_or_lt_of_le hk1 with hm0 | hm1
        · have hm_eq : m = 0 := by omega
          subst hm_eq
          rw [show chainElem 1 hk1 hkn = firstElem hn1 from rfl, hidx_first, eq_comm,
            Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro j _; omega
        · have hm_pos : 1 ≤ m := by omega
          have hprev := ihm hm_pos (by omega)
          let j₀ : Fin (n - 1) := ⟨m - 1, by omega⟩
          have hs := hstep_card S j₀
          have hj1 : j₀.1 + 1 = m := by dsimp [j₀]; omega
          have hj2 : j₀.1 + 2 = m + 1 := by dsimp [j₀]; omega
          rw [hj1, hj2] at hs
          have hc1 : ∀ (h1 : 1 ≤ j₀.1 + 1) (h2 : j₀.1 + 1 ≤ n),
              chainElem (j₀.1 + 1) h1 h2 = chainElem m hm_pos (by omega) :=
            fun _ _ ↦ Subtype.ext hj1
          have hc2 : ∀ (h1 : 1 ≤ j₀.1 + 2) (h2 : j₀.1 + 2 ≤ n),
              chainElem (j₀.1 + 2) h1 h2 = chainElem (m + 1) hk1 hkn :=
            fun _ _ ↦ Subtype.ext hj2
          have hle_step := hidx_step j₀; rw [hc1, hc2] at hle_step
          have hmono_step : (idx (chainElem m hm_pos (by omega))).1 ≤
              (idx (chainElem (m + 1) hk1 hkn)).1 := hidx_mono (by change m ≤ m + 1; omega)
          have hmem_iff : j₀ ∈ S ↔ (idx (chainElem m hm_pos (by omega))).1 <
              (idx (chainElem (m + 1) hk1 hkn)).1 := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; rw [hc1, hc2]; rfl
          by_cases hjS : j₀ ∈ S
          · have hlt := hmem_iff.mp hjS; rw [ite_eq_left hjS] at hs; omega
          · have hnlt : ¬ (idx (chainElem m hm_pos (by omega))).1 <
                (idx (chainElem (m + 1) hk1 hkn)).1 := fun h ↦ hjS (hmem_iff.mpr h)
            rw [ite_eq_right hjS] at hs; omega
    have hS_card : S.card = r - 1 := by
      have hn_eq := hcard_eq n hn1 le_rfl
      rw [show chainElem n hn1 le_rfl = lastElem hn1 from rfl, hidx_last,
        Finset.filter_eq_self.mpr fun j _ ↦ by omega] at hn_eq
      exact hn_eq.symm
    refine ⟨⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS_card⟩⟩,
      Subtype.ext (Subtype.ext (orderPreservingChain_ext fun x ↦ ?_))⟩
    change (eY ⟨(S.filter fun j : Fin (n - 1) ↦ j.1 + 1 < x.1).card, _⟩).1 = α.1.1.unop x
    have hx_eq := hcard_eq x.1 x.2.1 x.2.2
    rw [show chainElem x.1 x.2.1 x.2.2 = x from Subtype.ext rfl] at hx_eq
    rw [show (⟨(S.filter fun k : Fin (n - 1) ↦ k.1 + 1 < x.1).card, _⟩ : Fin r) = idx x from
      Fin.ext hx_eq.symm]
    exact congrArg Subtype.val (eY.apply_symm_apply ⟨α.1.1.unop x, _⟩)
  rw [← Nat.card_coe_set_eq,
    Nat.card_congr (Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).symm, Nat.card_eq_fintype_card,
    Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Order isomorphism between `Fin (Y.ncard - 1)` and `Y \ {(eY k).1}` skipping index `k`. -/
noncomputable def sdiffOrderIsoFin {n : ℕ} (Y : Set (Chain n))
    (eY : Fin Y.ncard ≃o Y) (k : Fin Y.ncard) :
    Fin (Y.ncard - 1) ≃o (Y \ {(eY k).1} : Set (Chain n)) where
  toFun i :=
    let idx : Fin Y.ncard := ⟨if i.1 < k.1 then i.1 else i.1 + 1,
      by have := i.2; have := k.2; split_ifs <;> omega⟩
    ⟨(eY idx).1, ⟨(eY idx).2, fun heq ↦ by
      have hinj : idx.1 = k.1 := congrArg Fin.val (eY.injective
        (Subtype.ext (Set.mem_singleton_iff.mp heq)))
      dsimp only [idx] at hinj; split_ifs at hinj <;> omega⟩⟩
  invFun u :=
    let t := eY.symm ⟨u.1, u.2.1⟩
    ⟨if t.1 < k.1 then t.1 else t.1 - 1, by
      have := t.2
      have htk : t.1 ≠ k.1 := fun h ↦ u.2.2 (Set.mem_singleton_iff.mpr (by
        simpa only [t, OrderIso.apply_symm_apply] using congrArg (fun q ↦ (eY q).1) (Fin.ext h)))
      split_ifs <;> omega⟩
  left_inv i := by
    refine Fin.ext ?_; dsimp only
    simp only [Subtype.coe_eta, OrderIso.symm_apply_apply]
    split_ifs <;> omega
  right_inv u := by
    refine Subtype.ext ?_; dsimp only
    let t := eY.symm ⟨u.1, u.2.1⟩
    have htk : t.1 ≠ k.1 := fun h ↦ u.2.2 (Set.mem_singleton_iff.mpr (by
      simpa only [t, OrderIso.apply_symm_apply] using congrArg (fun q ↦ (eY q).1) (Fin.ext h)))
    have hidx : (⟨if (if t.1 < k.1 then t.1 else t.1 - 1) < k.1 then
        (if t.1 < k.1 then t.1 else t.1 - 1) else
        (if t.1 < k.1 then t.1 else t.1 - 1) + 1,
        by have := t.2; split_ifs <;> omega⟩ : Fin Y.ncard) = t :=
      Fin.ext (by dsimp only; split_ifs <;> omega)
    exact (congrArg (fun q ↦ (eY q).1) hidx).trans
      (congrArg Subtype.val (eY.apply_symm_apply ⟨u.1, u.2.1⟩))
  map_rel_iff' {i j} := by
    refine Subtype.coe_le_coe.symm.trans (eY.le_iff_le.trans ?_)
    rw [Fin.le_def]; dsimp only; split_ifs <;> omega

lemma coe_sdiffOrderIsoFin_apply {n : ℕ} (Y : Set (Chain n))
    (eY : Fin Y.ncard ≃o Y) (k : Fin Y.ncard) (i : Fin (Y.ncard - 1)) :
    (sdiffOrderIsoFin Y eY k i).1 =
      (eY ⟨if i.1 < k.1 then i.1 else i.1 + 1,
        by have := i.2; have := k.2; split_ifs <;> omega⟩).1 := rfl

private lemma imSet_eq_sdiff_of_image_sdiff_captive {n : ℕ} {Y : Set (Chain n)}
    (hr1 : 1 < Y.ncard) {y : Chain n} (hy_cap : y ∈ captiveSet Y)
    {z : Chain n} (hzY : z ∈ Y) (hzy : z ≠ y)
    {β : restrictedRangeSubsemigroup Y}
    (him : β.1.1.unop '' (Y \ {z}) = Y \ {y}) :
    imSet β.1 = Y \ {y} := by
  classical
  have hyY : y ∈ Y := (mem_captiveSet_iff.mp hy_cap).1
  refine Set.Subset.antisymm (fun w hw ↦ ⟨β.2 hw, fun hwy ↦ ?_⟩)
    (him ▸ Set.image_subset_range _ _)
  rw [Set.mem_singleton_iff] at hwy; subst w
  obtain ⟨x₀, hx₀⟩ := mem_imSet_iff.mp hw
  let r := Y.ncard
  let eY : Fin r ≃o Y := Fintype.orderIsoFinOfCardEq Y
    (by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq])
  let vY : Fin r → Chain n := fun i ↦ (eY i).1
  have hvY_lt : ∀ {i j : Fin r}, i.1 < j.1 → (vY i).1 < (vY j).1 := fun h ↦
    eY.strictMono (Fin.lt_def.mpr h)
  let ka : Fin r := eY.symm ⟨z, hzY⟩
  let kb : Fin r := eY.symm ⟨y, hyY⟩
  have hkab : ka.1 ≠ kb.1 := fun h ↦ hzy (congrArg Subtype.val (eY.symm.injective (Fin.ext h)))
  have hka_val : vY ka = z := congrArg Subtype.val (eY.apply_symm_apply ⟨z, hzY⟩)
  have hkb_val : vY kb = y := congrArg Subtype.val (eY.apply_symm_apply ⟨y, hyY⟩)
  let eZ := sdiffOrderIsoFin Y eY ka
  let eW := sdiffOrderIsoFin Y eY kb
  let g : Fin (r - 1) → Fin (r - 1) := fun i ↦
    eW.symm ⟨β.1.1.unop (eZ i).1, by
      change _ ∈ Y \ {vY kb}; rw [hkb_val, ← him]
      exact ⟨(eZ i).1, by simpa only [vY, hka_val] using (eZ i).2, rfl⟩⟩
  have hg_mono : Monotone g := fun _ _ hij ↦ eW.symm.monotone (apply_mono β.1 (eZ.monotone hij))
  have hg_surj : Function.Surjective g := fun j ↦ by
    have hj_mem : (eW j).1 ∈ β.1.1.unop '' (Y \ {z}) := by
      rw [him, ← hkb_val]; exact (eW j).2
    obtain ⟨u, huZ, hu_eq⟩ := hj_mem
    refine ⟨eZ.symm ⟨u, by simpa only [vY, hka_val] using huZ⟩, ?_⟩
    dsimp only [g]; simp only [OrderIso.apply_symm_apply]
    exact (congrArg eW.symm (Subtype.ext hu_eq)).trans (eW.symm_apply_apply j)
  have hg_id := mono_surjective_fin_eq_id hg_mono hg_surj
  have hmap : ∀ (i : ℕ) (hi : i < r - 1),
      β.1.1.unop (vY ⟨if i < ka.1 then i else i + 1, by have := ka.2; split_ifs <;> omega⟩) =
        vY ⟨if i < kb.1 then i else i + 1, by have := kb.2; split_ifs <;> omega⟩ := fun i hi ↦ by
    have h1 := congrArg (fun k ↦ (eW k).1) (hg_id ⟨i, hi⟩)
    simpa only [g, eZ, eW, coe_sdiffOrderIsoFin_apply, vY, OrderIso.apply_symm_apply] using h1
  rcases (mem_captiveSet_iff.mp hy_cap).2 with hy1 | hyn | ⟨hy1, hyn, ym, hymY, yp, hypY, hmy, hpy⟩
  · have hkb0 : kb.1 = 0 := by
      by_contra hpos
      have h0lt := hvY_lt (show (⟨0, by omega⟩ : Fin r).1 < kb.1 by dsimp; omega)
      have h0ge := (vY ⟨0, by omega⟩).2.1; rw [hkb_val] at h0lt; omega
    have hstep := hmap 0 (by omega)
    have he0 : vY ⟨if 0 < ka.1 then 0 else 0 + 1, by have := ka.2; split_ifs <;> omega⟩ = y :=
      (congrArg vY (Fin.ext (by dsimp; split_ifs <;> omega))).trans hkb_val
    have hlt_y : y.1 <
        (vY ⟨if 0 < kb.1 then 0 else 0 + 1, by have := kb.2; split_ifs <;> omega⟩).1 := by
      have hlt' := hvY_lt (show kb.1 <
        (⟨if 0 < kb.1 then 0 else 0 + 1, by have := kb.2; split_ifs <;> omega⟩ : Fin r).1 by
        dsimp; split_ifs <;> omega)
      rwa [hkb_val] at hlt'
    rw [he0] at hstep
    have hle : (β.1.1.unop y).1 ≤ (β.1.1.unop x₀).1 :=
      apply_mono β.1 (by change y.1 ≤ x₀.1; have := x₀.2.1; omega)
    rw [hstep, hx₀] at hle; omega
  · have hkbr : kb.1 = r - 1 := by
      by_contra hlt; have := kb.2
      have h1 := hvY_lt (show kb.1 < (⟨r - 1, by omega⟩ : Fin r).1 by dsimp; omega)
      have := (vY ⟨r - 1, by omega⟩).2.2; rw [hkb_val] at h1; omega
    have hstep := hmap (r - 2) (by omega)
    have her : vY ⟨if r - 2 < ka.1 then r - 2 else r - 2 + 1,
        by have := ka.2; split_ifs <;> omega⟩ = y :=
      (congrArg vY (Fin.ext (by have := ka.2; dsimp; split_ifs <;> omega))).trans hkb_val
    have hlt_y : (vY ⟨if r - 2 < kb.1 then r - 2 else r - 2 + 1,
        by have := kb.2; split_ifs <;> omega⟩).1 < y.1 := by
      have hlt' := hvY_lt (show
        (⟨if r - 2 < kb.1 then r - 2 else r - 2 + 1,
          by have := kb.2; split_ifs <;> omega⟩ : Fin r).1 < kb.1 by
        dsimp; split_ifs <;> omega)
      rwa [hkb_val] at hlt'
    rw [her] at hstep
    have hle : (β.1.1.unop x₀).1 ≤ (β.1.1.unop y).1 :=
      apply_mono β.1 (by change x₀.1 ≤ y.1; have := x₀.2.2; omega)
    rw [hstep, hx₀] at hle; omega
  · let kbm : Fin r := eY.symm ⟨ym, hymY⟩
    let kbp : Fin r := eY.symm ⟨yp, hypY⟩
    have hkbm_val : vY kbm = ym := congrArg Subtype.val (eY.apply_symm_apply ⟨ym, hymY⟩)
    have hkbp_val : vY kbp = yp := congrArg Subtype.val (eY.apply_symm_apply ⟨yp, hypY⟩)
    have hkbm_lt : kbm.1 < kb.1 := eY.symm.strictMono (show ym < y by change ym.1 < y.1; omega)
    have hkbp_gt : kb.1 < kbp.1 := eY.symm.strictMono (show y < yp by change y.1 < yp.1; omega)
    have hkbm_eq : kbm.1 + 1 = kb.1 := by
      by_contra hne
      have h1 := hvY_lt (show kbm.1 < (⟨kbm.1 + 1, by have := kb.2; omega⟩ : Fin r).1 by
        dsimp; omega)
      have h2 := hvY_lt (show (⟨kbm.1 + 1, by have := kb.2; omega⟩ : Fin r).1 < kb.1 by
        dsimp; omega)
      rw [hkbm_val] at h1; rw [hkb_val] at h2; omega
    have hkbp_eq : kbp.1 = kb.1 + 1 := by
      by_contra hne
      have h1 := hvY_lt (show kb.1 < (⟨kb.1 + 1, by have := kbp.2; omega⟩ : Fin r).1 by
        dsimp; omega)
      have h2 := hvY_lt (show (⟨kb.1 + 1, by have := kbp.2; omega⟩ : Fin r).1 < kbp.1 by
        dsimp; omega)
      rw [hkb_val] at h1; rw [hkbp_val] at h2; omega
    have hkb_lt : kb.1 < r - 1 := by have := kbp.2; omega
    have hs1 := hmap (kb.1 - 1) (by omega)
    have hs2 := hmap kb.1 hkb_lt
    have hrhs1 : vY ⟨if kb.1 - 1 < kb.1 then kb.1 - 1 else kb.1 - 1 + 1,
        by have := kb.2; split_ifs <;> omega⟩ = ym :=
      (congrArg vY (Fin.ext (by dsimp; split_ifs <;> omega))).trans hkbm_val
    have hrhs2 : vY ⟨if kb.1 < kb.1 then kb.1 else kb.1 + 1,
        by have := kb.2; split_ifs <;> omega⟩ = yp :=
      (congrArg vY (Fin.ext (by dsimp; split_ifs <;> omega))).trans hkbp_val
    rw [hrhs1] at hs1; rw [hrhs2] at hs2
    rcases lt_or_gt_of_ne hkab with hlt | hgt
    · have hlhs1 : vY ⟨if kb.1 - 1 < ka.1 then kb.1 - 1 else kb.1 - 1 + 1,
          by have := ka.2; split_ifs <;> omega⟩ = y :=
        (congrArg vY (Fin.ext (by dsimp; split_ifs <;> omega))).trans hkb_val
      have hlhs2 : vY ⟨if kb.1 < ka.1 then kb.1 else kb.1 + 1,
          by have := ka.2; split_ifs <;> omega⟩ = yp :=
        (congrArg vY (Fin.ext (by dsimp; split_ifs <;> omega))).trans hkbp_val
      rw [hlhs1] at hs1; rw [hlhs2] at hs2
      by_cases hx_le : x₀.1 ≤ y.1
      · have : (β.1.1.unop x₀).1 ≤ (β.1.1.unop y).1 := apply_mono β.1 hx_le
        rw [hx₀, hs1] at this; omega
      · have : (β.1.1.unop yp).1 ≤ (β.1.1.unop x₀).1 :=
          apply_mono β.1 (by change yp.1 ≤ x₀.1; omega)
        rw [hx₀, hs2] at this; omega
    · have hlhs1 : vY ⟨if kb.1 - 1 < ka.1 then kb.1 - 1 else kb.1 - 1 + 1,
          by have := ka.2; split_ifs <;> omega⟩ = ym :=
        (congrArg vY (Fin.ext (by dsimp; split_ifs <;> omega))).trans hkbm_val
      have hlhs2 : vY ⟨if kb.1 < ka.1 then kb.1 else kb.1 + 1,
          by have := ka.2; split_ifs <;> omega⟩ = y :=
        (congrArg vY (Fin.ext (by dsimp; split_ifs <;> omega))).trans hkb_val
      rw [hlhs1] at hs1; rw [hlhs2] at hs2
      by_cases hx_le : x₀.1 ≤ ym.1
      · have : (β.1.1.unop x₀).1 ≤ (β.1.1.unop ym).1 := apply_mono β.1 hx_le
        rw [hx₀, hs1] at this; omega
      · have : (β.1.1.unop y).1 ≤ (β.1.1.unop x₀).1 :=
          apply_mono β.1 (by change y.1 ≤ x₀.1; omega)
        rw [hx₀, hs2] at this; omega

private lemma exists_restricted_with_imSet {n : ℕ} {Y Z : Set (Chain n)}
    (hZY : Z ⊆ Y) (hZ1 : 1 ≤ Z.ncard) (hZn : Z.ncard ≤ n) :
    ∃ α : restrictedRangeSubsemigroup Y, imSet α.1 = Z := by
  have hpos : 0 < (topRestrictedSet Z).ncard := by
    rw [ncard_topRestrictedSet hZ1 hZn]; exact Nat.choose_pos (by omega)
  obtain ⟨αZ, hαZ⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
  exact ⟨⟨αZ.1, αZ.2.trans hZY⟩, hαZ⟩

private lemma exists_mem_imSet_sdiff_captive {n : ℕ} {Y : Set (Chain n)}
    (hr1 : 1 < Y.ncard) (hrn : Y.ncard < n)
    {B : Set (restrictedRangeSubsemigroup Y)} (hB : IsGeneratingSet B)
    {y : Chain n} (hy : y ∈ captiveSet Y) :
    ∃ b ∈ B, imSet b.1 = Y \ {y} := by
  classical
  have hyY : y ∈ Y := (mem_captiveSet_iff.mp hy).1
  have hcard_sdiff : (Y \ {y}).ncard = Y.ncard - 1 := by
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hyY), Set.ncard_singleton]
  obtain ⟨α₀, hα₀⟩ := exists_restricted_with_imSet
    (Set.sdiff_subset : Y \ {y} ⊆ Y) (by omega) (by omega)
  have hcl : ∀ w ∈ Subsemigroup.closure B, imSet w.1 = Y \ {y} →
      ∃ b ∈ B, imSet b.1 = Y \ {y} := fun w hw ↦
    Subsemigroup.closure_induction
      (fun b hb him ↦ ⟨b, hb, him⟩)
      (fun μ ν _ _ ihμ ihν him ↦ by
        by_cases hμ : imSet μ.1 = Y \ {y}
        · exact ihμ hμ
        · refine ihν ?_
          have him' : imSet (μ.1 * ν.1) = Y \ {y} := him
          have hμ_le : (imSet μ.1).ncard ≤ Y.ncard := Set.ncard_le_ncard μ.2
          have hμ_ge : Y.ncard - 1 ≤ (imSet μ.1).ncard := by
            rw [← hcard_sdiff, ← him', imSet_mul]; exact Set.ncard_image_le (Set.toFinite _)
          rcases eq_or_lt_of_le hμ_le with hμ_top | hμ_lt
          · have hμY : imSet μ.1 = Y :=
              Set.eq_of_subset_of_ncard_le μ.2 (by omega) (Set.toFinite Y)
            have hνY : (ν.1.1.unop : Chain n → Chain n) '' Y = Y \ {y} := by
              have h1 := imSet_mul μ.1 ν.1; rw [him', hμY] at h1; exact h1.symm
            let f : Y → (Y \ {y} : Set (Chain n)) := fun u ↦
              ⟨ν.1.1.unop u.1, by rw [← hνY]; exact ⟨u.1, u.2, rfl⟩⟩
            have hnot_inj : ¬ Function.Injective f := fun hinj ↦ by
              have hc := Nat.card_le_card_of_injective f hinj
              rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, hcard_sdiff] at hc; omega
            unfold Function.Injective at hnot_inj; push Not at hnot_inj
            obtain ⟨u, v, hf_eq, huv_ne⟩ := hnot_inj
            have huv : u.1 ≠ v.1 := fun h ↦ huv_ne (Subtype.ext h)
            have hνuv : ν.1.1.unop u.1 = ν.1.1.unop v.1 := congrArg Subtype.val hf_eq
            obtain ⟨z, hzY, hzy, hνz⟩ : ∃ z ∈ Y, z ≠ y ∧
                (ν.1.1.unop : Chain n → Chain n) '' (Y \ {z}) = Y \ {y} := by
              by_cases huy : u.1 = y
              · refine ⟨v.1, v.2, fun hvy ↦ huv (huy.trans hvy.symm), ?_⟩
                rw [← hνY]; ext t; constructor
                · rintro ⟨x, ⟨hxY, _⟩, rfl⟩; exact ⟨x, hxY, rfl⟩
                · rintro ⟨x, hxY, rfl⟩
                  by_cases hxv : x = v.1
                  · exact ⟨u.1, ⟨u.2, huv⟩, hxv ▸ hνuv⟩
                  · exact ⟨x, ⟨hxY, hxv⟩, rfl⟩
              · refine ⟨u.1, u.2, huy, ?_⟩
                rw [← hνY]; ext t; constructor
                · rintro ⟨x, ⟨hxY, _⟩, rfl⟩; exact ⟨x, hxY, rfl⟩
                · rintro ⟨x, hxY, rfl⟩
                  by_cases hxu : x = u.1
                  · exact ⟨v.1, ⟨v.2, huv.symm⟩, hxu ▸ hνuv.symm⟩
                  · exact ⟨x, ⟨hxY, hxu⟩, rfl⟩
            exact imSet_eq_sdiff_of_image_sdiff_captive hr1 hy hzY hzy hνz
          · have hμ_card : (imSet μ.1).ncard = Y.ncard - 1 := by omega
            have hdiff_ne : (Y \ imSet μ.1).Nonempty := by
              by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
              have hsub : Y ⊆ imSet μ.1 := fun t ht ↦ by
                by_contra ht'; exact Set.eq_empty_iff_forall_notMem.mp hemp t ⟨ht, ht'⟩
              have := Set.ncard_le_ncard hsub; omega
            obtain ⟨z, hzY, hz_not⟩ := hdiff_ne
            have hμ_eq : imSet μ.1 = Y \ {z} := Set.eq_of_subset_of_ncard_le
              (fun t ht ↦ ⟨μ.2 ht, fun htz ↦ hz_not ((Set.mem_singleton_iff.mp htz) ▸ ht)⟩)
              (by rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hzY),
                    Set.ncard_singleton, hμ_card])
              (Set.toFinite _)
            have hzy : z ≠ y := fun h ↦ hμ (h ▸ hμ_eq)
            have hνZ : ν.1.1.unop '' (Y \ {z}) = Y \ {y} := by
              have h1 := imSet_mul μ.1 ν.1; rw [him', hμ_eq] at h1; exact h1.symm
            exact imSet_eq_sdiff_of_image_sdiff_captive hr1 hy hzY hzy hνZ) hw
  exact hcl α₀ ((isGeneratingSet_iff_forall_mem.mp hB) α₀) hα₀

lemma le_ncard_of_isGeneratingSet_restrictedRange {n : ℕ} {Y : Set (Chain n)}
    (hr1 : 1 < Y.ncard) (hrn : Y.ncard < n)
    {B : Set (restrictedRangeSubsemigroup Y)} (hB : IsGeneratingSet B) :
    (n - 1).choose (Y.ncard - 1) + (captiveSet Y).ncard ≤ B.ncard := by
  classical
  have htop_sub : topRestrictedSet Y ⊆ B := topRestrictedSet_subset_of_isGeneratingSet hB
  let pick : captiveSet Y → restrictedRangeSubsemigroup Y := fun y ↦
    (exists_mem_imSet_sdiff_captive hr1 hrn hB y.2).choose
  have hpick_B : ∀ y : captiveSet Y, pick y ∈ B := fun y ↦
    (exists_mem_imSet_sdiff_captive hr1 hrn hB y.2).choose_spec.1
  have hpick_im : ∀ y : captiveSet Y, imSet (pick y).1 = Y \ {y.1} := fun y ↦
    (exists_mem_imSet_sdiff_captive hr1 hrn hB y.2).choose_spec.2
  have hpick_inj : Function.Injective pick := fun y₁ y₂ heq ↦ by
    have him1 := hpick_im y₁; have him2 := hpick_im y₂; rw [heq] at him1
    have h_eq := him1.symm.trans him2
    refine Subtype.ext ?_; by_contra hne
    have hmem : y₁.1 ∈ Y \ {y₂.1} := ⟨(mem_captiveSet_iff.mp y₁.2).1, hne⟩
    rw [← h_eq] at hmem; exact hmem.2 rfl
  have hdisj : Disjoint (topRestrictedSet Y) (Set.range pick) :=
    Set.disjoint_left.mpr fun α hα ⟨y, hy⟩ ↦ by
      have hc1 : (imSet α.1).ncard = Y.ncard := congrArg Set.ncard hα
      have hc2 : (imSet α.1).ncard = Y.ncard - 1 := by
        rw [← hy, hpick_im y,
          Set.ncard_sdiff (Set.singleton_subset_iff.mpr (mem_captiveSet_iff.mp y.2).1),
          Set.ncard_singleton]
      omega
  have hunion_sub : topRestrictedSet Y ∪ Set.range pick ⊆ B :=
    Set.union_subset htop_sub (by rintro _ ⟨y, rfl⟩; exact hpick_B y)
  have hle := Set.ncard_le_ncard hunion_sub (Set.toFinite B)
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    ncard_topRestrictedSet (by omega) (by omega), Set.ncard_range_of_injective hpick_inj,
    Nat.card_coe_set_eq] at hle
  exact hle

private noncomputable def retFin {n : ℕ} {Y : Set (Chain n)} (hr1 : 1 ≤ Y.ncard)
    (eY : Fin Y.ncard ≃o Y) (x : Chain n) : Fin Y.ncard :=
  ⟨((Finset.univ : Finset (Fin (Y.ncard - 1))).filter fun q ↦
      (eY ⟨q.1 + 1, by have := q.2; omega⟩).1 ≤ x).card, by
    have hle := Finset.card_filter_le (Finset.univ : Finset (Fin (Y.ncard - 1)))
      (fun q ↦ (eY ⟨q.1 + 1, by have := q.2; omega⟩).1 ≤ x)
    rw [Finset.card_univ, Fintype.card_fin] at hle; omega⟩

private lemma retFin_mono {n : ℕ} {Y : Set (Chain n)} (hr1 : 1 ≤ Y.ncard)
    (eY : Fin Y.ncard ≃o Y) : Monotone (retFin hr1 eY) := by
  intro _ _ hxy; rw [Fin.le_def]; dsimp only [retFin]
  exact Finset.card_le_card fun q hq ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq.trans hxy

private lemma retFin_apply_eY {n : ℕ} {Y : Set (Chain n)} (hr1 : 1 ≤ Y.ncard)
    (eY : Fin Y.ncard ≃o Y) (t : Fin Y.ncard) :
    retFin hr1 eY (eY t).1 = t := by
  refine Fin.ext ?_; dsimp only [retFin]
  let S := (Finset.univ : Finset (Fin (Y.ncard - 1))).filter fun q ↦
    (eY ⟨q.1 + 1, by have := q.2; omega⟩).1 ≤ (eY t).1
  have hmem : ∀ q : Fin (Y.ncard - 1), q ∈ S ↔ q.1 < t.1 := fun q ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (Subtype.coe_le_coe.symm.trans eY.le_iff_le).trans
      ⟨fun h ↦ by change q.1 + 1 ≤ t.1 at h; omega, fun h ↦ by change q.1 + 1 ≤ t.1; omega⟩
  let e : Fin t.1 ≃ {q : Fin (Y.ncard - 1) // q ∈ S} :=
    { toFun := fun s ↦ ⟨⟨s.1, by have := s.2; have := t.2; omega⟩, (hmem _).mpr s.2⟩
      invFun := fun q ↦ ⟨q.1.1, (hmem q.1).mp q.2⟩
      left_inv := fun _ ↦ Fin.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
  rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_fin]

/-- Upper order-retraction from `Chain n` to `Fin Y.ncard` along `eY`. -/
noncomputable def retUpFin {n : ℕ} {Y : Set (Chain n)} (hr1 : 1 ≤ Y.ncard)
    (eY : Fin Y.ncard ≃o Y) (x : Chain n) : Fin Y.ncard :=
  ⟨((Finset.univ : Finset (Fin (Y.ncard - 1))).filter fun q ↦
      (eY ⟨q.1, by have := q.2; omega⟩).1 < x).card, by
    have hle := Finset.card_filter_le (Finset.univ : Finset (Fin (Y.ncard - 1)))
      (fun q ↦ (eY ⟨q.1, by have := q.2; omega⟩).1 < x)
    rw [Finset.card_univ, Fintype.card_fin] at hle; omega⟩

lemma retUpFin_mono {n : ℕ} {Y : Set (Chain n)} (hr1 : 1 ≤ Y.ncard)
    (eY : Fin Y.ncard ≃o Y) : Monotone (retUpFin hr1 eY) := by
  intro _ _ hxy; rw [Fin.le_def]; dsimp only [retUpFin]
  exact Finset.card_le_card fun q hq ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact lt_of_lt_of_le hq hxy

lemma retUpFin_apply_eY {n : ℕ} {Y : Set (Chain n)} (hr1 : 1 ≤ Y.ncard)
    (eY : Fin Y.ncard ≃o Y) (t : Fin Y.ncard) :
    retUpFin hr1 eY (eY t).1 = t := by
  refine Fin.ext ?_; dsimp only [retUpFin]
  let S := (Finset.univ : Finset (Fin (Y.ncard - 1))).filter fun q ↦
    (eY ⟨q.1, by have := q.2; omega⟩).1 < (eY t).1
  have hmem : ∀ q : Fin (Y.ncard - 1), q ∈ S ↔ q.1 < t.1 := fun q ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Subtype.coe_lt_coe.symm.trans eY.lt_iff_lt
  let e : Fin t.1 ≃ {q : Fin (Y.ncard - 1) // q ∈ S} :=
    { toFun := fun s ↦ ⟨⟨s.1, by have := s.2; have := t.2; omega⟩, (hmem _).mpr s.2⟩
      invFun := fun q ↦ ⟨q.1.1, (hmem q.1).mp q.2⟩
      left_inv := fun _ ↦ Fin.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
  rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_fin]

private noncomputable def extRestricted {n : ℕ} {Y : Set (Chain n)} (hr1 : 1 ≤ Y.ncard)
    (eY : Fin Y.ncard ≃o Y) (f : Fin Y.ncard → Fin Y.ncard) (hf : Monotone f) :
    restrictedRangeSubsemigroup Y :=
  ⟨mkOrderPreserving (fun x ↦ (eY (f (retFin hr1 eY x))).1)
    (fun _ _ hxy ↦ eY.monotone (hf (retFin_mono hr1 eY hxy))),
    by rintro _ ⟨_, rfl⟩; exact (eY _).2⟩

private lemma extRestricted_apply_eY {n : ℕ} {Y : Set (Chain n)} (hr1 : 1 ≤ Y.ncard)
    (eY : Fin Y.ncard ≃o Y) (f : Fin Y.ncard → Fin Y.ncard) (hf : Monotone f)
    (t : Fin Y.ncard) :
    (extRestricted hr1 eY f hf).1.1.unop (eY t).1 = (eY (f t)).1 := by
  change (eY (f (retFin hr1 eY (eY t).1))).1 = (eY (f t)).1
  rw [retFin_apply_eY]

private lemma imSet_extRestricted {n : ℕ} {Y : Set (Chain n)} (hr1 : 1 ≤ Y.ncard)
    (eY : Fin Y.ncard ≃o Y) (f : Fin Y.ncard → Fin Y.ncard) (hf : Monotone f) :
    imSet (extRestricted hr1 eY f hf).1 = Set.range (fun t : Fin Y.ncard ↦ (eY (f t)).1) := by
  ext y; rw [mem_imSet_iff, Set.mem_range]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨retFin hr1 eY x, hx⟩,
    fun ⟨t, ht⟩ ↦ ⟨(eY t).1, (extRestricted_apply_eY hr1 eY f hf t).trans ht⟩⟩

/-- Monotone index shift moving missing slot `a` to missing slot `b` while merging at `a`. -/
def shiftBetween (a b q : ℕ) : ℕ :=
  if a < b then (if a < q ∧ q ≤ b then q - 1 else q)
  else (if b ≤ q ∧ q < a then q + 1 else q)

lemma shiftBetween_def (a b q : ℕ) :
    shiftBetween a b q =
      if a < b then (if a < q ∧ q ≤ b then q - 1 else q)
      else (if b ≤ q ∧ q < a then q + 1 else q) := rfl

lemma shiftBetween_lt {r a b q : ℕ} (ha : a < r) (_hb : b < r) (hq : q < r) :
    shiftBetween a b q < r := by
  unfold shiftBetween; split_ifs <;> omega

lemma shiftBetween_mono (a b : ℕ) : Monotone (shiftBetween a b) := fun q₁ q₂ hq ↦ by
  unfold shiftBetween; split_ifs <;> omega

lemma split_fiber_factor {n : ℕ} {Y : Set (Chain n)} (hr1 : 1 < Y.ncard)
    (eY : Fin Y.ncard ≃o Y) {α : restrictedRangeSubsemigroup Y}
    {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n - 1)
    (hieq : α.1.1.unop (chainElem i hi1 (by omega)) =
      α.1.1.unop (chainElem (i + 1) (by omega) (by omega)))
    {km : Fin Y.ncard} (hkm : (eY km).1 ∉ imSet α.1) :
    let k₀ : Fin Y.ncard := eY.symm ⟨α.1.1.unop (chainElem i hi1 (by omega)),
      α.2 (apply_mem_imSet α.1 _)⟩
    ∃ δ : restrictedRangeSubsemigroup Y,
      (imSet α.1).ncard < (imSet δ.1).ncard ∧
      ∀ ρ : restrictedRangeSubsemigroup Y,
        (∀ q : Fin Y.ncard, ρ.1.1.unop (eY q).1 =
          (eY ⟨shiftBetween k₀.1 km.1 q.1, shiftBetween_lt k₀.2 km.2 q.2⟩).1) →
        δ * ρ = α := by
  intro k₀
  have hk₀_ne : k₀.1 ≠ km.1 := fun h ↦ hkm (by
    have h1 : (eY k₀).1 = (eY km).1 := congrArg (fun q ↦ (eY q).1) (Fin.ext h)
    have h2 : (eY k₀).1 = α.1.1.unop (chainElem i hi1 (by omega)) :=
      congrArg Subtype.val (eY.apply_symm_apply _)
    rw [← h1, h2]; exact apply_mem_imSet α.1 _)
  let tx : Chain n → Fin Y.ncard := fun x ↦ eY.symm ⟨α.1.1.unop x, α.2 (apply_mem_imSet α.1 x)⟩
  have htx_mono : Monotone tx := fun _ _ hxy ↦ eY.symm.monotone (apply_mono α.1 hxy)
  have htx_ne : ∀ x : Chain n, (tx x).1 ≠ km.1 := fun x h ↦ hkm (by
    have h1 : (eY (tx x)).1 = (eY km).1 := congrArg (fun q ↦ (eY q).1) (Fin.ext h)
    have h2 : (eY (tx x)).1 = α.1.1.unop x := congrArg Subtype.val (eY.apply_symm_apply _)
    rw [← h1, h2]; exact apply_mem_imSet α.1 x)
  have htx_i : tx (chainElem i hi1 (by omega)) = k₀ := rfl
  have htx_ip1 : tx (chainElem (i + 1) (by omega) (by omega)) = k₀ := by
    dsimp only [tx, k₀]; congr 1; exact Subtype.ext hieq.symm
  let idxNat : Chain n → ℕ := fun x ↦
    if k₀.1 < km.1 then (if i < x.1 ∧ (tx x).1 < km.1 then (tx x).1 + 1 else (tx x).1)
    else (if x.1 ≤ i ∧ km.1 < (tx x).1 then (tx x).1 - 1 else (tx x).1)
  have hidx_lt : ∀ x : Chain n, idxNat x < Y.ncard := fun x ↦ by
    have := (tx x).2; have := km.2; dsimp only [idxNat]; split_ifs <;> omega
  have hidx_mono : ∀ x y : Chain n, x ≤ y → idxNat x ≤ idxNat y := fun x y hxy ↦ by
    have hle_tx : (tx x).1 ≤ (tx y).1 := htx_mono hxy
    have hle_xy : x.1 ≤ y.1 := hxy
    have htx_le_k₀ : x.1 ≤ i → (tx x).1 ≤ k₀.1 := fun hxi ↦ htx_i ▸ htx_mono hxi
    have hk₀_le_ty : i < y.1 → k₀.1 ≤ (tx y).1 := fun hiy ↦
      htx_ip1 ▸ htx_mono (by change i + 1 ≤ y.1; omega)
    have hnx := htx_ne x; have hny := htx_ne y
    dsimp only [idxNat]; split_ifs <;> omega
  let δ : restrictedRangeSubsemigroup Y :=
    ⟨mkOrderPreserving (fun x ↦ (eY ⟨idxNat x, hidx_lt x⟩).1)
      (fun x y hxy ↦ eY.monotone (Fin.le_def.mpr (hidx_mono x y hxy))),
      by rintro _ ⟨_, rfl⟩; exact (eY _).2⟩
  have hfY_comp : ∀ x : Chain n, shiftBetween k₀.1 km.1 (idxNat x) = (tx x).1 := fun x ↦ by
    have hnx := htx_ne x
    have htx_le : x.1 ≤ i → (tx x).1 ≤ k₀.1 := fun hxi ↦ htx_i ▸ htx_mono hxi
    have hk₀_le : ¬ x.1 ≤ i → k₀.1 ≤ (tx x).1 := fun hxi ↦
      htx_ip1 ▸ htx_mono (by change i + 1 ≤ x.1; omega)
    unfold shiftBetween; dsimp only [idxNat]; split_ifs <;> omega
  let fY : Fin Y.ncard → Fin Y.ncard := fun q ↦ ⟨shiftBetween k₀.1 km.1 q.1,
    shiftBetween_lt k₀.2 km.2 q.2⟩
  have hmul : ∀ ρ : restrictedRangeSubsemigroup Y,
      (∀ q : Fin Y.ncard, ρ.1.1.unop (eY q).1 = (eY (fY q)).1) → δ * ρ = α := fun ρ hρ ↦
    Subtype.ext (orderPreservingChain_ext fun x ↦ by
      change ρ.1.1.unop (eY ⟨idxNat x, hidx_lt x⟩).1 = α.1.1.unop x
      rw [hρ ⟨idxNat x, hidx_lt x⟩]
      have hfin : fY ⟨idxNat x, hidx_lt x⟩ = tx x := Fin.ext (hfY_comp x)
      rw [hfin]; exact congrArg Subtype.val (eY.apply_symm_apply _))
  refine ⟨δ, ?_, hmul⟩
  have hfY_mono : Monotone fY := fun q₁ q₂ hq ↦ Fin.le_def.mpr (shiftBetween_mono k₀.1 km.1 hq)
  let ρ₀ := extRestricted (by omega) eY fY hfY_mono
  have hmul₀ : δ.1 * ρ₀.1 = α.1 :=
    congrArg Subtype.val (hmul ρ₀ (extRestricted_apply_eY (by omega) eY fY hfY_mono))
  let ci : Chain n := chainElem i hi1 (by omega)
  let cip1 : Chain n := chainElem (i + 1) (by omega) (by omega)
  have hu_ne : δ.1.1.unop ci ≠ δ.1.1.unop cip1 := fun heq ↦ by
    have hidx_eq : idxNat ci = idxNat cip1 :=
      congrArg Fin.val (eY.injective (Subtype.ext heq))
    have hci_val : ci.1 = i := rfl
    have hcip1_val : cip1.1 = i + 1 := rfl
    dsimp only [idxNat] at hidx_eq
    rw [htx_i, htx_ip1, hci_val, hcip1_val] at hidx_eq
    split_ifs at hidx_eq <;> omega
  have hρ_eq : ρ₀.1.1.unop (δ.1.1.unop ci) = ρ₀.1.1.unop (δ.1.1.unop cip1) := by
    change (δ.1 * ρ₀.1).1.unop ci = (δ.1 * ρ₀.1).1.unop cip1; rw [hmul₀]; exact hieq
  have him_sub : imSet α.1 ⊆ (ρ₀.1.1.unop : Chain n → Chain n) ''
      (imSet δ.1 \ {δ.1.1.unop cip1}) := by
    rw [← hmul₀, imSet_mul]; rintro _ ⟨u, hu, rfl⟩
    by_cases hu2 : u = δ.1.1.unop cip1
    · exact ⟨δ.1.1.unop ci, ⟨apply_mem_imSet δ.1 ci, hu_ne⟩, hu2 ▸ hρ_eq⟩
    · exact ⟨u, ⟨hu, hu2⟩, rfl⟩
  have hle1 := (Set.ncard_le_ncard him_sub (Set.toFinite _)).trans
    (Set.ncard_image_le (Set.toFinite _))
  have hδ_pos : 0 < (imSet δ.1).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨δ.1.1.unop ci, apply_mem_imSet δ.1 ci⟩
  rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr (apply_mem_imSet δ.1 cip1)),
    Set.ncard_singleton] at hle1
  omega

lemma isGeneratingSet_of_layer_pred {n : ℕ} {Y : Set (Chain n)}
    (hr1 : 1 < Y.ncard) (hrn : Y.ncard < n)
    {H : Set (restrictedRangeSubsemigroup Y)} (htop : topRestrictedSet Y ⊆ H)
    (hpred : ∀ α : restrictedRangeSubsemigroup Y,
      (imSet α.1).ncard = Y.ncard - 1 → α ∈ Subsemigroup.closure H) :
    IsGeneratingSet H := by
  classical
  rw [isGeneratingSet_iff_forall_mem]
  let r := Y.ncard
  let eY : Fin r ≃o Y := Fintype.orderIsoFinOfCardEq Y
    (by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq])
  suffices hall : ∀ (d : ℕ) (α : restrictedRangeSubsemigroup Y),
      r - (imSet α.1).ncard = d → α ∈ Subsemigroup.closure H from fun α ↦ hall _ α rfl
  intro d; refine Nat.strong_induction_on d fun d ih α hd ↦ ?_
  have hcard_le : (imSet α.1).ncard ≤ r := Set.ncard_le_ncard α.2
  rcases eq_or_lt_of_le hcard_le with hcard_eq | hcard_lt
  · exact Subsemigroup.subset_closure (htop (Set.eq_of_subset_of_ncard_le α.2
      (by omega) (Set.toFinite Y)))
  · rcases eq_or_lt_of_le (show (imSet α.1).ncard ≤ r - 1 by omega) with hcard_p | hcard_lt2
    · exact hpred α hcard_p
    · have hne1 : α.1 ≠ 1 := fun h1 ↦ by
        rw [h1, imSet_one, Set.ncard_univ, natCard_chain] at hcard_lt2; omega
      obtain ⟨i, hi1, hin, hieq⟩ := exists_adj_eq_of_ne_one hne1
      have hdiff_ne : (Y \ imSet α.1).Nonempty := by
        by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hsub : Y ⊆ imSet α.1 := fun t ht ↦ by
          by_contra ht'; exact Set.eq_empty_iff_forall_notMem.mp hemp t ⟨ht, ht'⟩
        have := Set.ncard_le_ncard hsub; omega
      obtain ⟨w, hwY, hw_not⟩ := hdiff_ne
      let km : Fin r := eY.symm ⟨w, hwY⟩
      have hkm : (eY km).1 ∉ imSet α.1 := by
        simpa only [km, OrderIso.apply_symm_apply] using hw_not
      obtain ⟨δ, hδ_gt, hδ_mul⟩ := split_fiber_factor hr1 eY hi1 hin hieq hkm
      let k₀ : Fin r := eY.symm ⟨α.1.1.unop (chainElem i hi1 (by omega)),
        α.2 (apply_mem_imSet α.1 _)⟩
      let fY : Fin r → Fin r := fun q ↦ ⟨shiftBetween k₀.1 km.1 q.1, shiftBetween_lt k₀.2 km.2 q.2⟩
      have hfY_mono : Monotone fY := fun _ _ hq ↦ Fin.le_def.mpr (shiftBetween_mono k₀.1 km.1 hq)
      let ρ := extRestricted (by omega) eY fY hfY_mono
      have hk₀_ne : k₀.1 ≠ km.1 := fun h ↦ hkm (by
        have h1 : (eY k₀).1 = (eY km).1 := congrArg (fun q ↦ (eY q).1) (Fin.ext h)
        have h2 : (eY k₀).1 = α.1.1.unop (chainElem i hi1 (by omega)) :=
          congrArg Subtype.val (eY.apply_symm_apply _)
        rw [← h1, h2]; exact apply_mem_imSet α.1 _)
      have hρ_im : imSet ρ.1 = Y \ {(eY km).1} := by
        rw [imSet_extRestricted]
        ext y; simp only [Set.mem_range, Set.mem_sdiff, Set.mem_singleton_iff]
        refine ⟨?_, fun ⟨hyY, hy_ne⟩ ↦ ?_⟩
        · rintro ⟨q, rfl⟩
          refine ⟨(eY _).2, fun heq ↦ ?_⟩
          have hfin : shiftBetween k₀.1 km.1 q.1 = km.1 :=
            congrArg Fin.val (eY.injective (Subtype.ext heq))
          unfold shiftBetween at hfin; split_ifs at hfin <;> omega
        · let t := eY.symm ⟨y, hyY⟩
          have htm : t.1 ≠ km.1 := fun h ↦ hy_ne (by
            have h1 : (eY t).1 = (eY km).1 := congrArg (fun q ↦ (eY q).1) (Fin.ext h)
            simpa only [t, OrderIso.apply_symm_apply] using h1)
          let qNat : ℕ := if k₀.1 < km.1 then (if k₀.1 ≤ t.1 ∧ t.1 < km.1 then t.1 + 1 else t.1)
            else (if km.1 < t.1 ∧ t.1 ≤ k₀.1 then t.1 - 1 else t.1)
          have hq_lt : qNat < r := by
            have := t.2; have := km.2; dsimp only [qNat]; split_ifs <;> omega
          refine ⟨⟨qNat, hq_lt⟩, ?_⟩
          have hf_eq : fY ⟨qNat, hq_lt⟩ = t := Fin.ext (by
            dsimp only [fY, qNat]; unfold shiftBetween; split_ifs <;> omega)
          rw [hf_eq]; exact congrArg Subtype.val (eY.apply_symm_apply _)
      have hρ_card : (imSet ρ.1).ncard = r - 1 := by
        rw [hρ_im, Set.ncard_sdiff (Set.singleton_subset_iff.mpr (eY km).2), Set.ncard_singleton]
      have hδ_le : (imSet δ.1).ncard ≤ r := Set.ncard_le_ncard δ.2
      have hδ_cl : δ ∈ Subsemigroup.closure H :=
        ih (r - (imSet δ.1).ncard) (by omega) δ rfl
      have hρ_cl : ρ ∈ Subsemigroup.closure H := hpred ρ hρ_card
      rw [← hδ_mul ρ (extRestricted_apply_eY (by omega) eY fY hfY_mono)]
      exact Subsemigroup.mul_mem _ hδ_cl hρ_cl

/-- Order-preserving relabeling of an $(r - 1)$-image transformation in $\mathcal{O}_n(Y)$ from
missing value `eY b` to missing value `eY a`. -/
noncomputable def relabelRestricted {n : ℕ} {Y : Set (Chain n)}
    (eY : Fin Y.ncard ≃o Y) {b : Fin Y.ncard}
    {α : restrictedRangeSubsemigroup Y} (hα : imSet α.1 = Y \ {(eY b).1})
    (a : Fin Y.ncard) : restrictedRangeSubsemigroup Y :=
  let eB := sdiffOrderIsoFin Y eY b
  let eA := sdiffOrderIsoFin Y eY a
  ⟨mkOrderPreserving
    (fun x ↦ (eA (eB.symm ⟨α.1.1.unop x, by rw [← hα]; exact apply_mem_imSet α.1 x⟩)).1)
    (fun _ _ hxy ↦ eA.monotone (eB.symm.monotone (apply_mono α.1 hxy))),
    by rintro _ ⟨_, rfl⟩; exact (eA _).2.1⟩

lemma imSet_relabelRestricted {n : ℕ} {Y : Set (Chain n)}
    (eY : Fin Y.ncard ≃o Y) {b : Fin Y.ncard}
    {α : restrictedRangeSubsemigroup Y} (hα : imSet α.1 = Y \ {(eY b).1})
    (a : Fin Y.ncard) :
    imSet (relabelRestricted eY hα a).1 = Y \ {(eY a).1} := by
  let eB := sdiffOrderIsoFin Y eY b
  let eA := sdiffOrderIsoFin Y eY a
  ext y; rw [mem_imSet_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ (eA _).2, fun hy ↦ ?_⟩
  have hmem : (eB (eA.symm ⟨y, hy⟩)).1 ∈ imSet α.1 := by rw [hα]; exact (eB _).2
  obtain ⟨x, hx⟩ := mem_imSet_iff.mp hmem
  refine ⟨x, ?_⟩
  change (eA (eB.symm ⟨α.1.1.unop x, _⟩)).1 = y
  have hsub : (⟨α.1.1.unop x, by rw [← hα]; exact apply_mem_imSet α.1 x⟩ :
      (Y \ {(eY b).1} : Set (Chain n))) = eB (eA.symm ⟨y, hy⟩) := Subtype.ext hx
  rw [hsub, OrderIso.symm_apply_apply]
  exact congrArg Subtype.val (eA.apply_symm_apply ⟨y, hy⟩)

lemma relabelRestricted_self {n : ℕ} {Y : Set (Chain n)}
    (eY : Fin Y.ncard ≃o Y) {b : Fin Y.ncard}
    {α : restrictedRangeSubsemigroup Y} (hα : imSet α.1 = Y \ {(eY b).1}) :
    relabelRestricted eY hα b = α :=
  Subtype.ext (orderPreservingChain_ext fun _ ↦
    congrArg Subtype.val ((sdiffOrderIsoFin Y eY b).apply_symm_apply _))

/-- Transition relation on missing-element indices induced by right-multiplying by an element of
`Subsemigroup.closure H`. -/
def StepRestricted {n : ℕ} {Y : Set (Chain n)} (eY : Fin Y.ncard ≃o Y)
    (H : Set (restrictedRangeSubsemigroup Y)) (a c : Fin Y.ncard) : Prop :=
  ∃ σ ∈ Subsemigroup.closure H,
    (σ.1.1.unop : Chain n → Chain n) '' (Y \ {(eY a).1}) = Y \ {(eY c).1}

lemma stepRestricted_def {n : ℕ} {Y : Set (Chain n)} (eY : Fin Y.ncard ≃o Y)
    (H : Set (restrictedRangeSubsemigroup Y)) (a c : Fin Y.ncard) :
    StepRestricted eY H a c =
      ∃ σ ∈ Subsemigroup.closure H,
        (σ.1.1.unop : Chain n → Chain n) '' (Y \ {(eY a).1}) = Y \ {(eY c).1} := rfl

lemma relabel_mem_of_reflTransGen {n : ℕ} {Y : Set (Chain n)}
    (eY : Fin Y.ncard ≃o Y) {H : Set (restrictedRangeSubsemigroup Y)}
    {b a c : Fin Y.ncard} {α : restrictedRangeSubsemigroup Y}
    (hα : imSet α.1 = Y \ {(eY b).1})
    (hpath : Relation.ReflTransGen (StepRestricted eY H) a c)
    (ha : relabelRestricted eY hα a ∈ Subsemigroup.closure H) :
    relabelRestricted eY hα c ∈ Subsemigroup.closure H := by
  induction hpath with
  | refl => exact ha
  | @tail u v _ huv ih =>
    obtain ⟨σ, hσ_cl, hσ_im⟩ := huv
    have hmul : relabelRestricted eY hα u * σ = relabelRestricted eY hα v := by
      let eU := sdiffOrderIsoFin Y eY u
      let eV := sdiffOrderIsoFin Y eY v
      let g : Fin (Y.ncard - 1) → Fin (Y.ncard - 1) := fun i ↦
        eV.symm ⟨σ.1.1.unop (eU i).1, by rw [← hσ_im]; exact ⟨(eU i).1, (eU i).2, rfl⟩⟩
      have hg_mono : Monotone g := fun _ _ hij ↦ eV.symm.monotone (apply_mono σ.1 (eU.monotone hij))
      have hg_surj : Function.Surjective g := fun j ↦ by
        have hj : (eV j).1 ∈ (σ.1.1.unop : Chain n → Chain n) '' (Y \ {(eY u).1}) := by
          rw [hσ_im]; exact (eV j).2
        obtain ⟨w, hwU, hw_eq⟩ := hj
        refine ⟨eU.symm ⟨w, hwU⟩, ?_⟩
        dsimp only [g]; simp only [OrderIso.apply_symm_apply]
        exact (congrArg eV.symm (Subtype.ext hw_eq)).trans (eV.symm_apply_apply j)
      have hg_id := mono_surjective_fin_eq_id hg_mono hg_surj
      refine Subtype.ext (orderPreservingChain_ext fun x ↦ ?_)
      let t := (sdiffOrderIsoFin Y eY b).symm ⟨α.1.1.unop x, by
        rw [← hα]; exact apply_mem_imSet α.1 x⟩
      change σ.1.1.unop (eU t).1 = (eV t).1
      simpa only [g, OrderIso.apply_symm_apply] using congrArg (fun k ↦ (eV k).1) (hg_id t)
    rw [← hmul]; exact Subsemigroup.mul_mem _ ih hσ_cl

lemma rightFree_top_exists {n : ℕ} {Y : Set (Chain n)} (hr1 : 1 < Y.ncard)
    (eY : Fin Y.ncard ≃o Y) {a g : Fin Y.ncard} (hag : a.1 < g.1)
    (hg_lt : (eY g).1.1 < n)
    (hg_not : chainElem ((eY g).1.1 + 1) (by omega) (by omega) ∉ Y) :
    ∃ τ ∈ topRestrictedSet Y, ∀ q : Fin Y.ncard,
      τ.1.1.unop (eY q).1 = (eY ⟨shiftBetween a.1 g.1 q.1, shiftBetween_lt a.2 g.2 q.2⟩).1 := by
  let xout : Chain n := chainElem ((eY g).1.1 + 1) (by omega) (by omega)
  have hxout_gt : ∀ q : Fin Y.ncard, q.1 ≤ g.1 → (eY q).1.1 < xout.1 := fun q hq ↦ by
    have hle : (eY q).1.1 ≤ (eY g).1.1 := eY.monotone (Fin.le_def.mpr hq)
    change (eY q).1.1 < (eY g).1.1 + 1; omega
  have hxout_lt : ∀ q : Fin Y.ncard, g.1 < q.1 → xout.1 < (eY q).1.1 := fun q hq ↦ by
    have hlt : (eY g).1.1 < (eY q).1.1 := eY.strictMono (Fin.lt_def.mpr hq)
    have hne : (eY q).1 ≠ xout := fun h ↦ hg_not (by change xout ∈ Y; rw [← h]; exact (eY q).2)
    have hne_val : (eY q).1.1 ≠ (eY g).1.1 + 1 := fun h ↦ hne (Subtype.ext h)
    change (eY g).1.1 + 1 < (eY q).1.1; omega
  have hret_le_g : ∀ x : Chain n, x.1 ≤ xout.1 → (retFin (by omega) eY x).1 ≤ g.1 :=
    fun x hx ↦ by
      have hsub : ((Finset.univ : Finset (Fin (Y.ncard - 1))).filter
          (fun u ↦ (eY ⟨u.1 + 1, by have := u.2; omega⟩).1 ≤ x)) ⊆
          ((Finset.univ : Finset (Fin (Y.ncard - 1))).filter
          (fun u ↦ (eY ⟨u.1 + 1, by have := u.2; omega⟩).1 ≤ (eY g).1)) := fun u hu ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        by_contra! hgt_u
        have hgt_idx : g.1 < u.1 + 1 := eY.lt_iff_lt.mp (Subtype.coe_lt_coe.mp hgt_u)
        have := hxout_lt ⟨u.1 + 1, by have := u.2; omega⟩ hgt_idx
        change _ ≤ x.1 at hu; omega
      have hc := Finset.card_le_card hsub
      have hg_ret := congrArg Fin.val (retFin_apply_eY (by omega) eY g)
      dsimp only [retFin] at hg_ret ⊢; omega
  let idxNat : Chain n → ℕ := fun x ↦
    if x.1 < xout.1 then shiftBetween a.1 g.1 (retFin (by omega) eY x).1
    else max g.1 (retFin (by omega) eY x).1
  have hidx_lt : ∀ x : Chain n, idxNat x < Y.ncard := fun x ↦ by
    have := (retFin (by omega) eY x).2; have := g.2
    have := shiftBetween_lt a.2 g.2 (retFin (by omega) eY x).2
    dsimp only [idxNat]; split_ifs <;> omega
  have hidx_mono : ∀ x y : Chain n, x ≤ y → idxNat x ≤ idxNat y := fun x y hxy ↦ by
    have hret : (retFin (by omega) eY x).1 ≤ (retFin (by omega) eY y).1 :=
      retFin_mono (by omega) eY hxy
    have hle_xy : x.1 ≤ y.1 := hxy
    dsimp only [idxNat]
    by_cases hx : x.1 < xout.1 <;> by_cases hy : y.1 < xout.1 <;>
      simp only [hx, hy, ↓reduceIte]
    · exact shiftBetween_mono a.1 g.1 hret
    · have hxg := hret_le_g x (by omega); unfold shiftBetween; split_ifs <;> omega
    · omega
    · omega
  let τ : restrictedRangeSubsemigroup Y :=
    ⟨mkOrderPreserving (fun x ↦ (eY ⟨idxNat x, hidx_lt x⟩).1)
      (fun x y hxy ↦ eY.monotone (Fin.le_def.mpr (hidx_mono x y hxy))),
      by rintro _ ⟨_, rfl⟩; exact (eY _).2⟩
  have hτ_on_Y : ∀ q : Fin Y.ncard,
      τ.1.1.unop (eY q).1 = (eY ⟨shiftBetween a.1 g.1 q.1, shiftBetween_lt a.2 g.2 q.2⟩).1 := by
    intro q; change (eY ⟨idxNat (eY q).1, _⟩).1 = _; congr 2; refine Fin.ext ?_
    dsimp only [idxNat]; rw [retFin_apply_eY]
    by_cases hqg : q.1 ≤ g.1
    · rw [ite_eq_left (hxout_gt q hqg)]
    · have hnot : ¬ (eY q).1.1 < xout.1 := by have := hxout_lt q (by omega); omega
      rw [ite_eq_right hnot]; unfold shiftBetween; split_ifs <;> omega
  refine ⟨τ, ?_, hτ_on_Y⟩
  ext y; rw [mem_imSet_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ (eY _).2, fun hy ↦ ?_⟩
  let t := eY.symm ⟨y, hy⟩
  have ht_val : (eY t).1 = y := congrArg Subtype.val (eY.apply_symm_apply _)
  by_cases htg : t = g
  · refine ⟨xout, ?_⟩; change (eY ⟨idxNat xout, _⟩).1 = y
    have hidx_xout : idxNat xout = g.1 := by
      have := hret_le_g xout le_rfl
      dsimp only [idxNat]; rw [ite_eq_right (lt_irrefl _)]; omega
    rw [show (⟨idxNat xout, hidx_lt xout⟩ : Fin Y.ncard) = g from Fin.ext hidx_xout,
      ← htg, ht_val]
  · let q : Fin Y.ncard :=
      ⟨if a.1 ≤ t.1 ∧ t.1 < g.1 then t.1 + 1 else t.1, by
        have := t.2; have := g.2; split_ifs <;> omega⟩
    refine ⟨(eY q).1, ?_⟩
    rw [hτ_on_Y q, ← ht_val]; congr 2
    have htg_val : t.1 ≠ g.1 := fun h ↦ htg (Fin.ext h)
    refine Fin.ext ?_; dsimp only [q]; unfold shiftBetween; split_ifs <;> omega

lemma leftFree_top_exists {n : ℕ} {Y : Set (Chain n)} (hr1 : 1 < Y.ncard)
    (eY : Fin Y.ncard ≃o Y) {h a : Fin Y.ncard} (hha : h.1 < a.1)
    (hh_gt : 1 < (eY h).1.1)
    (hh_not : chainElem ((eY h).1.1 - 1) (by omega) (by have := (eY h).1.2.2; omega) ∉ Y) :
    ∃ τ ∈ topRestrictedSet Y, ∀ q : Fin Y.ncard,
      τ.1.1.unop (eY q).1 = (eY ⟨shiftBetween a.1 h.1 q.1, shiftBetween_lt a.2 h.2 q.2⟩).1 := by
  let xout : Chain n := chainElem ((eY h).1.1 - 1) (by omega) (by have := (eY h).1.2.2; omega)
  have hxout_lt : ∀ q : Fin Y.ncard, h.1 ≤ q.1 → xout.1 < (eY q).1.1 := fun q hq ↦ by
    have hle : (eY h).1.1 ≤ (eY q).1.1 := eY.monotone (Fin.le_def.mpr hq)
    change (eY h).1.1 - 1 < (eY q).1.1; omega
  have hxout_gt : ∀ q : Fin Y.ncard, q.1 < h.1 → (eY q).1.1 < xout.1 := fun q hq ↦ by
    have hlt : (eY q).1.1 < (eY h).1.1 := eY.strictMono (Fin.lt_def.mpr hq)
    have hne : (eY q).1 ≠ xout := fun heq ↦ hh_not (by change xout ∈ Y; rw [← heq]; exact (eY q).2)
    have hne_val : (eY q).1.1 ≠ (eY h).1.1 - 1 := fun heq ↦ hne (Subtype.ext heq)
    change (eY q).1.1 < (eY h).1.1 - 1; omega
  have hret_ge_h : ∀ x : Chain n, xout.1 ≤ x.1 → h.1 ≤ (retUpFin (by omega) eY x).1 :=
    fun x hx ↦ by
      have hsub : ((Finset.univ : Finset (Fin (Y.ncard - 1))).filter
          (fun u ↦ (eY ⟨u.1, by have := u.2; omega⟩).1 < (eY h).1)) ⊆
          ((Finset.univ : Finset (Fin (Y.ncard - 1))).filter
          (fun u ↦ (eY ⟨u.1, by have := u.2; omega⟩).1 < x)) := fun u hu ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        have hlt_h : u.1 < h.1 := eY.lt_iff_lt.mp (Subtype.coe_lt_coe.mp hu)
        have := hxout_gt ⟨u.1, by have := u.2; omega⟩ hlt_h
        change (eY ⟨u.1, _⟩).1.1 < x.1; omega
      have hc := Finset.card_le_card hsub
      have hh_ret := congrArg Fin.val (retUpFin_apply_eY (by omega) eY h)
      dsimp only [retUpFin] at hh_ret ⊢; omega
  let idxNat : Chain n → ℕ := fun x ↦
    if xout.1 < x.1 then shiftBetween a.1 h.1 (retUpFin (by omega) eY x).1
    else min h.1 (retUpFin (by omega) eY x).1
  have hidx_lt : ∀ x : Chain n, idxNat x < Y.ncard := fun x ↦ by
    have := (retUpFin (by omega) eY x).2; have := h.2
    have := shiftBetween_lt a.2 h.2 (retUpFin (by omega) eY x).2
    dsimp only [idxNat]; split_ifs <;> omega
  have hidx_mono : ∀ x y : Chain n, x ≤ y → idxNat x ≤ idxNat y := fun x y hxy ↦ by
    have hret : (retUpFin (by omega) eY x).1 ≤ (retUpFin (by omega) eY y).1 :=
      retUpFin_mono (by omega) eY hxy
    have hle_xy : x.1 ≤ y.1 := hxy
    dsimp only [idxNat]
    by_cases hx : xout.1 < x.1 <;> by_cases hy : xout.1 < y.1 <;>
      simp only [hx, hy, ↓reduceIte]
    · exact shiftBetween_mono a.1 h.1 hret
    · omega
    · have hyh := hret_ge_h y (by omega); unfold shiftBetween; split_ifs <;> omega
    · omega
  let τ : restrictedRangeSubsemigroup Y :=
    ⟨mkOrderPreserving (fun x ↦ (eY ⟨idxNat x, hidx_lt x⟩).1)
      (fun x y hxy ↦ eY.monotone (Fin.le_def.mpr (hidx_mono x y hxy))),
      by rintro _ ⟨_, rfl⟩; exact (eY _).2⟩
  have hτ_on_Y : ∀ q : Fin Y.ncard,
      τ.1.1.unop (eY q).1 = (eY ⟨shiftBetween a.1 h.1 q.1, shiftBetween_lt a.2 h.2 q.2⟩).1 := by
    intro q; change (eY ⟨idxNat (eY q).1, _⟩).1 = _; congr 2; refine Fin.ext ?_
    dsimp only [idxNat]; rw [retUpFin_apply_eY]
    by_cases hhq : h.1 ≤ q.1
    · rw [ite_eq_left (hxout_lt q hhq)]
    · have hnot : ¬ xout.1 < (eY q).1.1 := by have := hxout_gt q (by omega); omega
      rw [ite_eq_right hnot]; unfold shiftBetween; split_ifs <;> omega
  refine ⟨τ, ?_, hτ_on_Y⟩
  ext y; rw [mem_imSet_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ (eY _).2, fun hy ↦ ?_⟩
  let t := eY.symm ⟨y, hy⟩
  have ht_val : (eY t).1 = y := congrArg Subtype.val (eY.apply_symm_apply _)
  by_cases hth : t = h
  · refine ⟨xout, ?_⟩; change (eY ⟨idxNat xout, _⟩).1 = y
    have hidx_xout : idxNat xout = h.1 := by
      have := hret_ge_h xout le_rfl
      dsimp only [idxNat]; rw [ite_eq_right (lt_irrefl _)]; omega
    rw [show (⟨idxNat xout, hidx_lt xout⟩ : Fin Y.ncard) = h from Fin.ext hidx_xout,
      ← hth, ht_val]
  · let q : Fin Y.ncard :=
      ⟨if h.1 < t.1 ∧ t.1 ≤ a.1 then t.1 - 1 else t.1, by
        have := t.2; have := a.2; split_ifs <;> omega⟩
    refine ⟨(eY q).1, ?_⟩
    rw [hτ_on_Y q, ← ht_val]; congr 2
    have hth_val : t.1 ≠ h.1 := fun heq ↦ hth (Fin.ext heq)
    refine Fin.ext ?_; dsimp only [q]; unfold shiftBetween; split_ifs <;> omega

/-- Extension of a monotone index map `f : Fin Y.ncard → Fin Y.ncard` to an element of
`restrictedRangeSubsemigroup Y` via `retUpFin`. -/
noncomputable def extUpRestricted {n : ℕ} {Y : Set (Chain n)} (hr1 : 1 ≤ Y.ncard)
    (eY : Fin Y.ncard ≃o Y) (f : Fin Y.ncard → Fin Y.ncard) (hf : Monotone f) :
    restrictedRangeSubsemigroup Y :=
  ⟨mkOrderPreserving (fun x ↦ (eY (f (retUpFin hr1 eY x))).1)
    (fun _ _ hxy ↦ eY.monotone (hf (retUpFin_mono hr1 eY hxy))),
    by rintro _ ⟨_, rfl⟩; exact (eY _).2⟩

lemma extUpRestricted_apply_eY {n : ℕ} {Y : Set (Chain n)} (hr1 : 1 ≤ Y.ncard)
    (eY : Fin Y.ncard ≃o Y) (f : Fin Y.ncard → Fin Y.ncard) (hf : Monotone f)
    (t : Fin Y.ncard) :
    (extUpRestricted hr1 eY f hf).1.1.unop (eY t).1 = (eY (f t)).1 := by
  change (eY (f (retUpFin hr1 eY (eY t).1))).1 = (eY (f t)).1
  rw [retUpFin_apply_eY]

lemma imSet_extUpRestricted {n : ℕ} {Y : Set (Chain n)} (hr1 : 1 ≤ Y.ncard)
    (eY : Fin Y.ncard ≃o Y) (f : Fin Y.ncard → Fin Y.ncard) (hf : Monotone f) :
    imSet (extUpRestricted hr1 eY f hf).1 = Set.range (fun t : Fin Y.ncard ↦ (eY (f t)).1) := by
  ext y; rw [mem_imSet_iff, Set.mem_range]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨retUpFin hr1 eY x, hx⟩,
    fun ⟨t, ht⟩ ↦ ⟨(eY t).1, (extUpRestricted_apply_eY hr1 eY f hf t).trans ht⟩⟩

lemma image_sdiff_of_shiftBetween {n : ℕ} {Y : Set (Chain n)}
    (eY : Fin Y.ncard ≃o Y) {a c : Fin Y.ncard} (_hac : a.1 ≠ c.1)
    {σ : restrictedRangeSubsemigroup Y}
    (hσ : ∀ q : Fin Y.ncard,
      σ.1.1.unop (eY q).1 = (eY ⟨shiftBetween a.1 c.1 q.1, shiftBetween_lt a.2 c.2 q.2⟩).1) :
    (σ.1.1.unop : Chain n → Chain n) '' (Y \ {(eY a).1}) = Y \ {(eY c).1} := by
  ext y; constructor
  · rintro ⟨u, ⟨huY, hua⟩, rfl⟩
    let q := eY.symm ⟨u, huY⟩
    have hq_val : (eY q).1 = u := congrArg Subtype.val (eY.apply_symm_apply _)
    have hqa : q.1 ≠ a.1 := fun h ↦ hua (Set.mem_singleton_iff.mpr (by
      rw [← hq_val]; exact congrArg (fun k ↦ (eY k).1) (Fin.ext h)))
    rw [← hq_val, hσ q]
    refine ⟨(eY _).2, fun heq ↦ ?_⟩
    have hfin : shiftBetween a.1 c.1 q.1 = c.1 :=
      congrArg Fin.val (eY.injective (Subtype.ext (Set.mem_singleton_iff.mp heq)))
    unfold shiftBetween at hfin; split_ifs at hfin <;> omega
  · rintro ⟨hyY, hyc⟩
    let t := eY.symm ⟨y, hyY⟩
    have ht_val : (eY t).1 = y := congrArg Subtype.val (eY.apply_symm_apply _)
    have htc : t.1 ≠ c.1 := fun h ↦ hyc (Set.mem_singleton_iff.mpr (by
      rw [← ht_val]; exact congrArg (fun k ↦ (eY k).1) (Fin.ext h)))
    let qNat : ℕ := if a.1 < c.1 then (if a.1 ≤ t.1 ∧ t.1 < c.1 then t.1 + 1 else t.1)
      else (if c.1 < t.1 ∧ t.1 ≤ a.1 then t.1 - 1 else t.1)
    have hq_lt : qNat < Y.ncard := by
      have := t.2; have := c.2; dsimp only [qNat]; split_ifs <;> omega
    have hqa : qNat ≠ a.1 := by dsimp only [qNat]; split_ifs <;> omega
    let q : Fin Y.ncard := ⟨qNat, hq_lt⟩
    refine ⟨(eY q).1, ⟨(eY q).2, fun heq ↦ hqa (congrArg Fin.val
      (eY.injective (Subtype.ext (Set.mem_singleton_iff.mp heq))))⟩, ?_⟩
    rw [hσ q, ← ht_val]; congr 2; refine Fin.ext ?_
    dsimp only [q, qNat]; unfold shiftBetween; split_ifs <;> omega

lemma orderIso_sub_le {n : ℕ} {Y : Set (Chain n)} (eY : Fin Y.ncard ≃o Y)
    {u v : Fin Y.ncard} (huv : u.1 ≤ v.1) :
    v.1 - u.1 ≤ (eY v).1.1 - (eY u).1.1 := by
  suffices ∀ (d : ℕ) (u v : Fin Y.ncard), v.1 - u.1 = d → u.1 ≤ v.1 →
      d ≤ (eY v).1.1 - (eY u).1.1 from this _ u v rfl huv
  intro d; induction d with
  | zero => intros; omega
  | succ d ih =>
    intro u v hd huv
    let v' : Fin Y.ncard := ⟨v.1 - 1, by have := v.2; omega⟩
    have h1 := ih u v' (by dsimp [v']; omega) (by dsimp [v']; omega)
    have h2 : (eY v').1.1 < (eY v).1.1 := eY.strictMono (Fin.lt_def.mpr (by dsimp [v']; omega))
    have h3 : (eY u).1.1 ≤ (eY v').1.1 := eY.monotone (Fin.le_def.mpr (by dsimp [v']; omega))
    change (eY v').1.1 < (eY v).1.1 at h2; change (eY u).1.1 ≤ (eY v').1.1 at h3; omega

end Papers.arxiv_2507_04900
