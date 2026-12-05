module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saintan Wu, Sen-Peng Eu, Kuo-Han Ku,
   Yu-Sheng Shih, "Combinatorial proofs of Petrie Pieri rule and Plethystic Pieri rule",
   arXiv:2509.16872, https://arxiv.org/abs/2509.16872v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16872.PlethysticPieri
public import Papers.arxiv_2509_16872.RefinedPieri

import PaperLib.RepresentationTheory.Symmetric.Alternating

/-!
# Combinatorial Proof of the Plethystic Murnaghan–Nakayama Rule

Combines the refined Petrie Pieri signed-sum formula (`petrieNumber_eq_sum_goodPair`) from
`Papers.arxiv_2509_16872.RefinedPieri` with the generating-series plethysm–Petrie bridge,
alternating Pieri cancellation (`sum_subdiagrams_interlacedBy_isVerticalStrip`), and
$\omega$-conjugation identities from `Papers.arxiv_2509_16872.PlethysticPieri` to establish the
combinatorial Plethystic Murnaghan–Nakayama rules for $(e_n \circ p_k) s_\mu$ (via left-justified
$k$-ribbon chains) and $(h_n \circ p_k) s_\mu$ (via top-justified $k$-ribbon chains).

All results in this module depend only on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `fst_rimHookBottomLeftCell`, `isLeftJustifiedStep_and_card_iff`, `rimHookEndContent`,
  `IsTopJustifiedRimHook`, `isTopJustifiedStep_and_card_iff`,
  `isLeftJustifiedRimHook_transpose_iff`, `IsTopJustifiedChain`,
  `isLeftJustifiedChain_transpose_iff`.
- `LeftJustifiedRibbonChain`, `TopJustifiedRibbonChain`,
  `topJustifiedRibbonChainEquivLeftJustifiedTranspose`,
  `totalHeight_topJustifiedEquivLeftJustifiedTranspose_add`.
- `schurCoeff_plethysmPsum_esymm_mul_schur`, `plethysmPsum_esymm_mul_schur`,
  `schurCoeff_plethysmPsum_hsymm_mul_schur`, `plethysmPsum_hsymm_mul_schur`,
  `plethysmPsum_two_two_bot_nonvacuity`.

## Source correspondence

Source: `Rev1-Petri.tex` (`arXiv:2509.16872v2`):
- `thm:plethysticPieri` (`L406--410`) & `sec:Plethysm` (`§7`, `L2045--2101`):
  `LeftJustifiedRibbonChain`, `schurCoeff_plethysmPsum_esymm_mul_schur`,
  `plethysmPsum_esymm_mul_schur`, `TopJustifiedRibbonChain`,
  `topJustifiedRibbonChainEquivLeftJustifiedTranspose`,
  `schurCoeff_plethysmPsum_hsymm_mul_schur`, `plethysmPsum_hsymm_mul_schur`.
-/

public section

namespace Papers.arxiv_2509_16872

open Finset TauCeti
open YoungDiagram (ofPartition)
open scoped GoodPair

section RibbonChains
/-! ### 1. Border-Justification Equivalence, Ribbon Chains, and Transpose Duality -/

/-- The row coordinate of `rimHookBottomLeftCell` agrees with `rimHookBottomRow`. -/
@[simp, grind =]
theorem fst_rimHookBottomLeftCell (lam nu : YoungDiagram) :
    (rimHookBottomLeftCell lam nu).1 = rimHookBottomRow lam nu := by
  rw [rimHookBottomLeftCell_def, rimHookBottomRow_def]; split_ifs <;> rfl

/-- Under `base ≤ prev`, `IsLeftJustifiedStep base prev cur` together with
`cur.card = prev.card + k` is equivalent to `IsLeftJustifiedRimHook k base prev cur`. -/
theorem isLeftJustifiedStep_and_card_iff (k : ℕ) {base prev : YoungDiagram} (hbase : base ≤ prev)
    (cur : YoungDiagram) :
    IsLeftJustifiedStep base prev cur ∧ cur.card = prev.card + k ↔
      IsLeftJustifiedRimHook k base prev cur := by
  rw [isLeftJustifiedStep_def, isLeftJustifiedRimHook_iff, fst_rimHookBottomLeftCell]
  exact ⟨fun ⟨⟨_, hr, hrow⟩, hc⟩ ↦ ⟨hr, hc, hrow⟩, fun ⟨hr, hc, hrow⟩ ↦ ⟨⟨hbase, hr, hrow⟩, hc⟩⟩

/-- Ending content of a rim hook `lam / nu`, defined as the content of `rimHookTopRightCell`. -/
def rimHookEndContent (lam nu : YoungDiagram) : ℤ :=
  YoungDiagram.cellContent (rimHookTopRightCell lam nu)

/-- Definitional formula for `rimHookEndContent`. -/
theorem rimHookEndContent_def (lam nu : YoungDiagram) :
    rimHookEndContent lam nu = YoungDiagram.cellContent (rimHookTopRightCell lam nu) := (rfl)

/-- Under diagram transposition, the starting content of `lam.transpose / nu.transpose` equals
`-rimHookEndContent lam nu`. -/
theorem rimHookStartContent_transpose {lam nu : YoungDiagram} (h : lam.IsRimHook nu) :
    rimHookStartContent lam.transpose nu.transpose = -rimHookEndContent lam nu := by
  rw [← cellContent_rimHookBottomLeftCell (isRimHook_transpose h),
    rimHookBottomLeftCell_transpose h, YoungDiagram.cellContent_swap, rimHookEndContent_def]

/-- A ribbon step `cur / prev` is a **top-justified $k$-ribbon relative to `base`** when
`cur.IsRimHook prev`, `cur.card = prev.card + k`, and its top-rightmost cell lies on the top
border of `• / base`. -/
def IsTopJustifiedRimHook (k : ℕ) (base prev cur : YoungDiagram) : Prop :=
  cur.IsRimHook prev ∧ cur.card = prev.card + k ∧
    prev.colLen (rimHookTopRightCell cur prev).2 = base.colLen (rimHookTopRightCell cur prev).2

/-- Unfolding characterization of `IsTopJustifiedRimHook`. -/
theorem isTopJustifiedRimHook_iff (k : ℕ) (base prev cur : YoungDiagram) :
    IsTopJustifiedRimHook k base prev cur ↔
      cur.IsRimHook prev ∧ cur.card = prev.card + k ∧
        prev.colLen (rimHookTopRightCell cur prev).2 =
          base.colLen (rimHookTopRightCell cur prev).2 := Iff.rfl

/-- Under `base ≤ prev`, `IsTopJustifiedStep base prev cur` together with
`cur.card = prev.card + k` is equivalent to `IsTopJustifiedRimHook k base prev cur`. -/
theorem isTopJustifiedStep_and_card_iff (k : ℕ) {base prev : YoungDiagram} (hbase : base ≤ prev)
    (cur : YoungDiagram) :
    IsTopJustifiedStep base prev cur ∧ cur.card = prev.card + k ↔
      IsTopJustifiedRimHook k base prev cur := by
  rw [isTopJustifiedStep_def, isTopJustifiedRimHook_iff]
  exact ⟨fun ⟨⟨_, hr, hcol⟩, hc⟩ ↦ ⟨hr, hc, hcol⟩, fun ⟨hr, hc, hcol⟩ ↦ ⟨⟨hbase, hr, hcol⟩, hc⟩⟩

/-- Transpose duality between `IsLeftJustifiedRimHook` and `IsTopJustifiedRimHook`. -/
@[simp, grind =]
theorem isLeftJustifiedRimHook_transpose_iff (k : ℕ) (base prev cur : YoungDiagram) :
    IsLeftJustifiedRimHook k base.transpose prev.transpose cur.transpose ↔
      IsTopJustifiedRimHook k base prev cur := by
  rw [isLeftJustifiedRimHook_iff, isTopJustifiedRimHook_iff, isRimHook_transpose_iff,
    YoungDiagram.card_transpose, YoungDiagram.card_transpose]
  refine and_congr_right fun hrim ↦ and_congr_right fun _ ↦ ?_
  rw [← fst_rimHookBottomLeftCell, rimHookBottomLeftCell_transpose hrim, Prod.fst_swap,
    YoungDiagram.rowLen_transpose, YoungDiagram.rowLen_transpose]

/-- Dual transpose characterization of `IsTopJustifiedRimHook`. -/
@[simp, grind =]
theorem isTopJustifiedRimHook_transpose_iff (k : ℕ) (base prev cur : YoungDiagram) :
    IsTopJustifiedRimHook k base.transpose prev.transpose cur.transpose ↔
      IsLeftJustifiedRimHook k base prev cur := by
  have h := (isLeftJustifiedRimHook_transpose_iff k base.transpose prev.transpose
    cur.transpose).symm
  rwa [YoungDiagram.transpose_transpose, YoungDiagram.transpose_transpose,
    YoungDiagram.transpose_transpose] at h

/-- Predicate on `cur :: steps` saying `steps` is a sequence of top-justified $k$-ribbons relative
to `base` ending at `lam`, canonically ordered by strictly increasing `rimHookEndContent`. -/
def IsTopJustifiedChain (k : ℕ) (base lam : YoungDiagram) :
    YoungDiagram → List YoungDiagram → Prop
  | cur, [] => cur = lam
  | cur, next :: rest =>
    IsTopJustifiedRimHook k base cur next ∧
      (∀ next' ∈ rest.head?, rimHookEndContent next cur < rimHookEndContent next' next) ∧
      IsTopJustifiedChain k base lam next rest

/-- Evaluation of `IsTopJustifiedChain` on the empty list. -/
@[simp, grind =]
theorem isTopJustifiedChain_nil (k : ℕ) (base lam cur : YoungDiagram) :
    IsTopJustifiedChain k base lam cur [] ↔ cur = lam := by rw [IsTopJustifiedChain]

/-- Evaluation of `IsTopJustifiedChain` on a nonempty list. -/
@[simp, grind =]
theorem isTopJustifiedChain_cons (k : ℕ) (base lam cur next : YoungDiagram)
    (rest : List YoungDiagram) :
    IsTopJustifiedChain k base lam cur (next :: rest) ↔
      IsTopJustifiedRimHook k base cur next ∧
        (∀ next' ∈ rest.head?, rimHookEndContent next cur < rimHookEndContent next' next) ∧
        IsTopJustifiedChain k base lam next rest := by rw [IsTopJustifiedChain]

/-- **Chain transpose duality**: mapping `YoungDiagram.transpose` across `ds` identifies
`IsLeftJustifiedChain` on transposed diagrams with `IsTopJustifiedChain`. -/
@[simp, grind =]
theorem isLeftJustifiedChain_transpose_iff (k : ℕ) (base lam cur : YoungDiagram)
    (ds : List YoungDiagram) :
    IsLeftJustifiedChain k base.transpose lam.transpose cur.transpose
        (ds.map YoungDiagram.transpose) ↔
      IsTopJustifiedChain k base lam cur ds := by
  induction ds generalizing cur with
  | nil => simp [YoungDiagram.transpose_eq_iff]
  | cons next rest ih =>
    rw [List.map_cons, isLeftJustifiedChain_cons, isTopJustifiedChain_cons,
      isLeftJustifiedRimHook_transpose_iff]
    refine and_congr_right fun hstep ↦ ?_
    have hrim1 : next.IsRimHook cur := ((isTopJustifiedRimHook_iff _ _ _ _).mp hstep).1
    refine ⟨fun ⟨hord, hrest⟩ ↦ ?_, fun ⟨hord, hrest⟩ ↦ ?_⟩
    · have hrest' := (ih next).mp hrest; refine ⟨?_, hrest'⟩
      cases rest with
      | nil => simp
      | cons next' rest' =>
        have hrim2 : next'.IsRimHook next :=
          ((isTopJustifiedRimHook_iff _ _ _ _).mp
            ((isTopJustifiedChain_cons _ _ _ _ _ _).mp hrest').1).1
        simp only [List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq,
          forall_eq'] at hord ⊢
        rw [rimHookStartContent_transpose hrim2, rimHookStartContent_transpose hrim1] at hord
        omega
    · refine ⟨?_, (ih next).mpr hrest⟩
      cases rest with
      | nil => simp
      | cons next' rest' =>
        have hrim2 : next'.IsRimHook next :=
          ((isTopJustifiedRimHook_iff _ _ _ _).mp
            ((isTopJustifiedChain_cons _ _ _ _ _ _).mp hrest).1).1
        simp only [List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq,
          forall_eq'] at hord ⊢
        rw [rimHookStartContent_transpose hrim2, rimHookStartContent_transpose hrim1]; omega

private theorem interlacedBy_self (mu : YoungDiagram) : mu.InterlacedBy mu :=
  YoungDiagram.interlacedBy_iff.mpr fun i ↦ ⟨mu.rowLen_anti i (i + 1) (Nat.le_succ i), le_rfl⟩

private theorem map_transpose_invol (ds : List YoungDiagram) :
    (ds.map YoungDiagram.transpose).map YoungDiagram.transpose = ds := by
  induction ds with
  | nil => rfl
  | cons d rest ih => simp [ih]

private theorem isLeftJustifiedChain_of_nu_eq {k : ℕ} {lam mu ν : YoungDiagram}
    (p : GoodPair k lam mu) (h : p.nu = ν) : IsLeftJustifiedChain k ν lam ν p.ds := by
  have hch := p.isLeftJustifiedChain; generalize p.ds = ds at hch ⊢; rwa [h] at hch

/-- Canonical finite carrier of length-`n` left-justified $k$-ribbon chains from `mu` to `lam`. -/
abbrev LeftJustifiedRibbonChain (k n : ℕ) (mu lam : YoungDiagram) : Type :=
  { ds : List YoungDiagram // ds.length = n ∧ IsLeftJustifiedChain k mu lam mu ds }

/-- Total height `∑ ht(Θ_i)` of a left-justified $k$-ribbon chain `Θ`. -/
def LeftJustifiedRibbonChain.totalHeight {k n : ℕ} {mu lam : YoungDiagram}
    (Θ : LeftJustifiedRibbonChain k n mu lam) : ℕ :=
  (((mu :: Θ.1).zip Θ.1).map fun xy ↦ xy.2.rimHookHeight xy.1).sum

/-- Definitional formula for `LeftJustifiedRibbonChain.totalHeight`. -/
theorem LeftJustifiedRibbonChain.totalHeight_def {k n : ℕ} {mu lam : YoungDiagram}
    (Θ : LeftJustifiedRibbonChain k n mu lam) :
    Θ.totalHeight = (((mu :: Θ.1).zip Θ.1).map fun xy ↦ xy.2.rimHookHeight xy.1).sum := (rfl)

/-- Equivalence between `LeftJustifiedRibbonChain k n mu lam` and `{ p : GoodPair k lam mu //
p.nu = mu ∧ p.ds.length = n }`. -/
def leftJustifiedRibbonChainEquivGoodPairSubtype (k n : ℕ) (mu lam : YoungDiagram) :
    LeftJustifiedRibbonChain k n mu lam ≃
      { p : GoodPair k lam mu // p.nu = mu ∧ p.ds.length = n } where
  toFun Θ := ⟨GoodPair.mk mu Θ.1 (interlacedBy_self mu) Θ.2.2,
    ⟨GoodPair.nu_mk _ _ _ _,
      (congrArg List.length (GoodPair.ds_mk mu Θ.1 (interlacedBy_self mu) Θ.2.2)).trans Θ.2.1⟩⟩
  invFun q := ⟨q.1.ds, q.2.2, isLeftJustifiedChain_of_nu_eq q.1 q.2.1⟩
  left_inv _ := Subtype.ext (GoodPair.ds_mk _ _ _ _)
  right_inv q := Subtype.ext
    (GoodPair.ext ((GoodPair.nu_mk _ _ _ _).trans q.2.1.symm) (GoodPair.ds_mk _ _ _ _))

/-- Canonical `Fintype` instance on `LeftJustifiedRibbonChain k n mu lam`. -/
noncomputable scoped instance instFintypeLeftJustifiedRibbonChain (k n : ℕ)
    (mu lam : YoungDiagram) : Fintype (LeftJustifiedRibbonChain k n mu lam) := by
  classical
  exact Fintype.ofEquiv _ (leftJustifiedRibbonChainEquivGoodPairSubtype k n mu lam).symm

/-- Canonical finite carrier of length-`n` top-justified $k$-ribbon chains from `mu` to `lam`. -/
abbrev TopJustifiedRibbonChain (k n : ℕ) (mu lam : YoungDiagram) : Type :=
  { ds : List YoungDiagram // ds.length = n ∧ IsTopJustifiedChain k mu lam mu ds }

/-- Total height `∑ ht(Θ_i)` of a top-justified $k$-ribbon chain `Θ`. -/
def TopJustifiedRibbonChain.totalHeight {k n : ℕ} {mu lam : YoungDiagram}
    (Θ : TopJustifiedRibbonChain k n mu lam) : ℕ :=
  (((mu :: Θ.1).zip Θ.1).map fun xy ↦ xy.2.rimHookHeight xy.1).sum

/-- Definitional formula for `TopJustifiedRibbonChain.totalHeight`. -/
theorem TopJustifiedRibbonChain.totalHeight_def {k n : ℕ} {mu lam : YoungDiagram}
    (Θ : TopJustifiedRibbonChain k n mu lam) :
    Θ.totalHeight = (((mu :: Θ.1).zip Θ.1).map fun xy ↦ xy.2.rimHookHeight xy.1).sum := (rfl)

/-- **Transpose equivalence** between top-justified $k$-ribbon chains on `lam / mu` and
left-justified $k$-ribbon chains on `lam.transpose / mu.transpose`. -/
def topJustifiedRibbonChainEquivLeftJustifiedTranspose (k n : ℕ) (mu lam : YoungDiagram) :
    TopJustifiedRibbonChain k n mu lam ≃
      LeftJustifiedRibbonChain k n mu.transpose lam.transpose where
  toFun Θ := ⟨Θ.1.map YoungDiagram.transpose, (List.length_map _).trans Θ.2.1,
    (isLeftJustifiedChain_transpose_iff k mu lam mu Θ.1).mpr Θ.2.2⟩
  invFun Θ' := ⟨Θ'.1.map YoungDiagram.transpose, (List.length_map _).trans Θ'.2.1, by
    have h := (isLeftJustifiedChain_transpose_iff k mu lam mu (Θ'.1.map YoungDiagram.transpose)).mp
    rw [map_transpose_invol] at h; exact h Θ'.2.2⟩
  left_inv Θ := Subtype.ext (map_transpose_invol Θ.1)
  right_inv Θ' := Subtype.ext (map_transpose_invol Θ'.1)

/-- Canonical `Fintype` instance on `TopJustifiedRibbonChain k n mu lam`. -/
noncomputable scoped instance instFintypeTopJustifiedRibbonChain (k n : ℕ) (mu lam : YoungDiagram) :
    Fintype (TopJustifiedRibbonChain k n mu lam) :=
  Fintype.ofEquiv _ (topJustifiedRibbonChainEquivLeftJustifiedTranspose k n mu lam).symm

/-- **Total-height duality under transposition**: for `1 ≤ k`, the total heights of `Θ` and its
transposed left-justified chain sum to `n * (k - 1)`. -/
theorem totalHeight_topJustifiedEquivLeftJustifiedTranspose_add {k n : ℕ} (hk : 1 ≤ k)
    {mu lam : YoungDiagram} (Θ : TopJustifiedRibbonChain k n mu lam) :
    (topJustifiedRibbonChainEquivLeftJustifiedTranspose k n mu lam Θ).totalHeight +
        Θ.totalHeight = n * (k - 1) := by
  have haux : ∀ (cur : YoungDiagram) (ds : List YoungDiagram),
      IsTopJustifiedChain k mu lam cur ds →
      (((cur.transpose :: ds.map YoungDiagram.transpose).zip
          (ds.map YoungDiagram.transpose)).map fun xy ↦ xy.2.rimHookHeight xy.1).sum +
        (((cur :: ds).zip ds).map fun xy ↦ xy.2.rimHookHeight xy.1).sum =
        ds.length * (k - 1) := by
    intro cur ds hch; induction ds generalizing cur with
    | nil => simp
    | cons next rest ih =>
      rw [isTopJustifiedChain_cons] at hch
      obtain ⟨hrim, hcard, _⟩ := (isTopJustifiedRimHook_iff _ _ _ _).mp hch.1
      have hht := rimHookHeight_transpose_add hrim
      have hstep_sum : next.transpose.rimHookHeight cur.transpose + next.rimHookHeight cur =
          k - 1 := by omega
      simp only [List.map_cons, List.zip_cons_cons, List.sum_cons, List.length_cons]
      have hrec := ih next hch.2.2; rw [Nat.succ_mul]; omega
  rw [LeftJustifiedRibbonChain.totalHeight_def, TopJustifiedRibbonChain.totalHeight_def]
  exact (haux mu Θ.1 Θ.2.2).trans (by rw [Θ.2.1])

end RibbonChains

section PlethysticPieriRule
/-! ### 2. Combinatorial Proof of the Dual Plethystic Murnaghan–Nakayama Rule -/

private theorem card_of_isLeftJustifiedChain {k : ℕ} {base lam cur : YoungDiagram}
    {ds : List YoungDiagram} (h : IsLeftJustifiedChain k base lam cur ds) :
    lam.card = cur.card + k * ds.length := by
  induction ds generalizing cur with
  | nil => rw [isLeftJustifiedChain_nil] at h; subst h; simp
  | cons next rest ih =>
    rw [isLeftJustifiedChain_cons] at h
    have hc := ((isLeftJustifiedRimHook_iff _ _ _ _).mp h.1).2.1
    rw [ih h.2.2, hc, List.length_cons]; ring

private theorem goodPair_signWeight_eq_of_nu_ds {k : ℕ} {lam mu₁ mu₂ : YoungDiagram}
    (p : GoodPair k lam mu₁) (q : GoodPair k lam mu₂) (hnu : p.nu = q.nu) (hds : p.ds = q.ds) :
    p.signWeight = q.signWeight := by
  rw [GoodPair.signWeight_eq_neg_one_pow, GoodPair.signWeight_eq_neg_one_pow,
    GoodPair.length_tilings, GoodPair.length_tilings,
    GoodPair.totalHeight_eq_sum_rimHookHeight, GoodPair.totalHeight_eq_sum_rimHookHeight,
    hnu, hds]

private theorem sum_verticalStrip_petrieNumber_eq {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k)
    {M L : YoungDiagram} {n : ℕ} (hcard : L.card = M.card + k * n) :
    (-1 : R) ^ n *
        ∑ κ ∈ L.subdiagrams.filter (fun κ ↦ κ.IsVerticalStrip M),
          (-1 : R) ^ (κ.card - M.card) * (petrieNumber k L κ : R) =
      ∑ Θ : LeftJustifiedRibbonChain k n M L, (-1 : R) ^ Θ.totalHeight := by
  classical
  let W : YoungDiagram → R := fun ν ↦
    ∑ q : { q : GoodPair k L ν // q.nu = ν }, (q.1.signWeight : R)
  have hpet_sub : ∀ κ : YoungDiagram, (petrieNumber k L κ : R) =
      ∑ ν ∈ L.subdiagrams, if ν.InterlacedBy κ then W ν else 0 := fun κ ↦ by
    rw [petrieNumber_eq_sum_goodPair hk L κ, Int.cast_sum,
      ← Finset.sum_fiberwise_of_maps_to (g := GoodPair.nu) (t := L.subdiagrams)
        (fun p _ ↦ YoungDiagram.mem_subdiagrams.mpr p.le_nu_and_nu_le.2)]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    by_cases hint : ν.InterlacedBy κ
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hint).elim, ← Finset.sum_coe_sort]
      let e : { p ∈ (univ : Finset (GoodPair k L κ)) | p.nu = ν } ≃
          { q : GoodPair k L ν // q.nu = ν } :=
        { toFun := fun p ↦
            ⟨GoodPair.mk ν p.1.ds (interlacedBy_self ν)
              (isLeftJustifiedChain_of_nu_eq p.1 (mem_filter.mp p.2).2), GoodPair.nu_mk _ _ _ _⟩
          invFun := fun q ↦
            ⟨GoodPair.mk ν q.1.ds hint (isLeftJustifiedChain_of_nu_eq q.1 q.2),
              mem_filter.mpr ⟨mem_univ _, GoodPair.nu_mk _ _ _ _⟩⟩
          left_inv := fun p ↦
            Subtype.ext (GoodPair.ext (by simp [(mem_filter.mp p.2).2]) (by simp))
          right_inv := fun q ↦ Subtype.ext (GoodPair.ext (by simp [q.2]) (by simp)) }
      exact Fintype.sum_equiv e _ _ fun p ↦ congrArg Int.cast
        (goodPair_signWeight_eq_of_nu_ds p.1 (e p).1
          ((mem_filter.mp p.2).2.trans (e p).2.symm) (GoodPair.ds_mk _ _ _ _).symm)
    · rw [ite_eq_right_iff.mpr fun h ↦ (hint h).elim]
      exact Finset.sum_eq_zero fun p hp ↦ (hint ((mem_filter.mp hp).2 ▸ p.interlaced)).elim
  have hswap : ∑ κ ∈ L.subdiagrams.filter (fun κ ↦ κ.IsVerticalStrip M),
        (-1 : R) ^ (κ.card - M.card) * (petrieNumber k L κ : R) =
      if M ∈ L.subdiagrams then W M else 0 := by
    have hstep1 : ∀ κ ∈ L.subdiagrams.filter (fun κ ↦ κ.IsVerticalStrip M),
        (-1 : R) ^ (κ.card - M.card) * (petrieNumber k L κ : R) =
          ∑ ν ∈ L.subdiagrams,
            (if ν.InterlacedBy κ then (-1 : R) ^ (κ.card - M.card) * W ν else 0) := fun κ _ ↦ by
      rw [hpet_sub κ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ν _ ↦ by split_ifs <;> ring
    rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
    have hstep2 : ∀ ν ∈ L.subdiagrams,
        (∑ κ ∈ L.subdiagrams.filter (fun κ ↦ κ.IsVerticalStrip M),
            if ν.InterlacedBy κ then (-1 : R) ^ (κ.card - M.card) * W ν else 0) =
          if ν = M then W M else 0 := fun ν hν ↦ by
      have hνL : ν ≤ L := YoungDiagram.mem_subdiagrams.mp hν
      rw [← Finset.sum_filter]
      have hfilt : (L.subdiagrams.filter (fun κ ↦ κ.IsVerticalStrip M)).filter
            (fun κ ↦ ν.InterlacedBy κ) =
          ν.subdiagrams.filter (fun κ ↦ ν.InterlacedBy κ ∧ κ.IsVerticalStrip M) := by
        ext κ; simp only [mem_filter, YoungDiagram.mem_subdiagrams]
        exact ⟨fun ⟨⟨_, hv⟩, hi⟩ ↦ ⟨hi.le, hi, hv⟩,
          fun ⟨hκν, hi, hv⟩ ↦ ⟨⟨hκν.trans hνL, hv⟩, hi⟩⟩
      rw [hfilt, ← Finset.sum_mul]
      by_cases heq : ν = M
      · subst heq; rw [ite_eq_left rfl, sum_subdiagrams_interlacedBy_isVerticalStrip_self, one_mul]
      · rw [ite_eq_right heq, sum_subdiagrams_interlacedBy_isVerticalStrip_of_ne heq, zero_mul]
    rw [Finset.sum_congr rfl hstep2, Finset.sum_ite_eq']
  rw [hswap]
  by_cases hML : M ∈ L.subdiagrams
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hML).elim]; dsimp only [W]; rw [Finset.mul_sum]
    have hlen_eq : ∀ q : { q : GoodPair k L M // q.nu = M }, q.1.ds.length = n := fun q ↦ by
      have hc := card_of_isLeftJustifiedChain (isLeftJustifiedChain_of_nu_eq q.1 q.2)
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) (by omega : k * q.1.ds.length = k * n)
    let e : { q : GoodPair k L M // q.nu = M } ≃ LeftJustifiedRibbonChain k n M L :=
      (Equiv.subtypeEquivRight fun q ↦ ⟨fun hnu ↦ ⟨hnu, hlen_eq ⟨q, hnu⟩⟩, fun h ↦ h.1⟩).trans
        (leftJustifiedRibbonChainEquivGoodPairSubtype k n M L).symm
    refine Fintype.sum_equiv e _ _ fun q ↦ ?_
    have he_ht : (e q).totalHeight =
        (((M :: q.1.ds).zip q.1.ds).map fun xy ↦ xy.2.rimHookHeight xy.1).sum := rfl
    rw [q.1.signWeight_eq_neg_one_pow, q.1.length_tilings, hlen_eq q,
      q.1.totalHeight_eq_sum_rimHookHeight, q.2, ← he_ht, Int.cast_pow, Int.cast_neg,
      Int.cast_one, pow_add, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
      one_pow, one_mul]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hML h).elim, mul_zero]
    have : IsEmpty (LeftJustifiedRibbonChain k n M L) :=
      ⟨fun Θ ↦ hML (YoungDiagram.mem_subdiagrams.mpr Θ.2.2.isUnordered.le)⟩
    simp

/-- **Dual Plethystic Murnaghan–Nakayama rule (Schur-coefficient form)**: for `1 ≤ k`, `μ ⊢ m₀`,
and `lam ⊢ m₀ + k * n`, the coefficient of $s_\lambda$ in $(e_n \circ p_k) s_\mu$ equals
$\sum_\Theta (-1)^{\mathrm{ht}(\Theta)}$ over length-$n$ left-justified $k$-ribbon chains $\Theta$
from $\mu$ to $\lambda$. -/
theorem schurCoeff_plethysmPsum_esymm_mul_schur {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k)
    (m₀ n : ℕ) (μ : m₀.Partition) (lam : (m₀ + k * n).Partition) :
    (stableSchurBasis R (m₀ + k * n)).repr
        (((plethysmPsum R k hk (DirectSum.of _ n (stableEsymm R n)) *
          DirectSum.of _ m₀ (stableSchur R μ)) : SymmetricFunction R) (m₀ + k * n)) lam =
      ∑ Θ : LeftJustifiedRibbonChain k n (ofPartition μ) (ofPartition lam),
        (-1 : R) ^ Θ.totalHeight := by
  rw [schurCoeff_plethysmPsum_esymm_mul_schur_eq_sum_verticalStrip_petrieNumber hk m₀ n μ lam]
  exact sum_verticalStrip_petrieNumber_eq hk (by simp [YoungDiagram.card_ofPartition])

/-- **Dual Plethystic Murnaghan–Nakayama rule**: graded Schur expansion of
$(e_n \circ p_k) s_\mu$ in `SymmetricFunction R`. -/
theorem plethysmPsum_esymm_mul_schur {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k)
    (m₀ n : ℕ) (μ : m₀.Partition) :
    plethysmPsum R k hk (DirectSum.of _ n (stableEsymm R n)) *
        DirectSum.of _ m₀ (stableSchur R μ) =
      ∑ lam : (m₀ + k * n).Partition,
        (∑ Θ : LeftJustifiedRibbonChain k n (ofPartition μ) (ofPartition lam),
          (-1 : R) ^ Θ.totalHeight) •
          DirectSum.of _ (m₀ + k * n) (stableSchur R lam) := by
  rw [plethysmPsum_esymm_mul_schur_eq_sum_petrieNumber hk m₀ n μ]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [sum_verticalStrip_petrieNumber_eq hk (by simp [YoungDiagram.card_ofPartition])]

end PlethysticPieriRule

section ConjugateCorollary
/-! ### 3. Conjugate Plethystic Murnaghan–Nakayama Rule for $(h_n \circ p_k) s_\mu$ -/

private theorem neg_one_pow_mul_sum_leftJustified_transpose {R : Type*} [CommRing R]
    {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (mu lam : YoungDiagram) :
    (-1 : R) ^ (n * (k - 1)) *
        (∑ Θ' : LeftJustifiedRibbonChain k n mu.transpose lam.transpose,
          (-1 : R) ^ Θ'.totalHeight) =
      ∑ Θ : TopJustifiedRibbonChain k n mu lam, (-1 : R) ^ Θ.totalHeight := by
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (topJustifiedRibbonChainEquivLeftJustifiedTranspose k n mu lam).symm _ _
    fun Θ' ↦ ?_
  let Θ := (topJustifiedRibbonChainEquivLeftJustifiedTranspose k n mu lam).symm Θ'
  have hsum := totalHeight_topJustifiedEquivLeftJustifiedTranspose_add hk Θ
  rw [Equiv.apply_symm_apply] at hsum; rw [← hsum, pow_add]
  calc ((-1 : R) ^ Θ'.totalHeight * (-1 : R) ^ Θ.totalHeight) * (-1 : R) ^ Θ'.totalHeight
      = ((-1 : R) ^ Θ'.totalHeight * (-1 : R) ^ Θ'.totalHeight) * (-1 : R) ^ Θ.totalHeight := by
          ring
    _ = (-1 : R) ^ Θ.totalHeight := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- **Plethystic Murnaghan–Nakayama rule for $(h_n \circ p_k) s_\mu$ (Schur-coefficient form)**:
for `1 ≤ k`, `μ ⊢ m₀`, and `lam ⊢ m₀ + k * n`, the coefficient of $s_\lambda$ in
$(h_n \circ p_k) s_\mu$ equals $\sum_\Theta (-1)^{\mathrm{ht}(\Theta)}$ over length-$n$
top-justified $k$-ribbon chains $\Theta$ from $\mu$ to $\lambda$. -/
theorem schurCoeff_plethysmPsum_hsymm_mul_schur {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k)
    (m₀ n : ℕ) (μ : m₀.Partition) (lam : (m₀ + k * n).Partition) :
    (stableSchurBasis R (m₀ + k * n)).repr
        (((plethysmPsum R k hk (DirectSum.of _ n (stableHsymm R n)) *
          DirectSum.of _ m₀ (stableSchur R μ)) : SymmetricFunction R) (m₀ + k * n)) lam =
      ∑ Θ : TopJustifiedRibbonChain k n (ofPartition μ) (ofPartition lam),
        (-1 : R) ^ Θ.totalHeight := by
  have h := schurCoeff_plethysmPsum_hsymm_mul_schur_conjugate (R := R) hk m₀ n μ.conjugate lam
  rw [Nat.Partition.conjugate_conjugate,
    schurCoeff_plethysmPsum_esymm_mul_schur hk m₀ n μ.conjugate lam.conjugate,
    YoungDiagram.ofPartition_conjugate, YoungDiagram.ofPartition_conjugate] at h
  exact h.trans (neg_one_pow_mul_sum_leftJustified_transpose hk n (ofPartition μ) (ofPartition lam))

/-- **Plethystic Murnaghan–Nakayama rule for $(h_n \circ p_k) s_\mu$**: graded Schur expansion in
`SymmetricFunction R` over top-justified $k$-ribbon chains. -/
theorem plethysmPsum_hsymm_mul_schur {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k)
    (m₀ n : ℕ) (μ : m₀.Partition) :
    plethysmPsum R k hk (DirectSum.of _ n (stableHsymm R n)) *
        DirectSum.of _ m₀ (stableSchur R μ) =
      ∑ lam : (m₀ + k * n).Partition,
        (∑ Θ : TopJustifiedRibbonChain k n (ofPartition μ) (ofPartition lam),
          (-1 : R) ^ Θ.totalHeight) •
          DirectSum.of _ (m₀ + k * n) (stableSchur R lam) := by
  rw [plethysmPsum_hsymm_mul_schur_of_conjugate_eq_sum hk
    (plethysmPsum_esymm_mul_schur hk m₀ n μ.conjugate)]
  let conjEquiv : (m₀ + k * n).Partition ≃ (m₀ + k * n).Partition :=
    { toFun := Nat.Partition.conjugate, invFun := Nat.Partition.conjugate,
      left_inv := Nat.Partition.conjugate_conjugate,
      right_inv := Nat.Partition.conjugate_conjugate }
  refine Fintype.sum_equiv conjEquiv _ _ fun lam ↦ ?_
  have hlam : conjEquiv lam = lam.conjugate := rfl
  have hlam_tr : ofPartition lam = (ofPartition lam.conjugate).transpose := by
    rw [← YoungDiagram.ofPartition_conjugate, Nat.Partition.conjugate_conjugate]
  rw [hlam, YoungDiagram.ofPartition_conjugate, hlam_tr,
    neg_one_pow_mul_sum_leftJustified_transpose hk n (ofPartition μ) (ofPartition lam.conjugate)]

end ConjugateCorollary

section NonVacuity
/-! ### 4. Concrete Non-Vacuity Verification at $n = 2, k = 2$ -/

private theorem eq_horizontal_of_colLen_le_one {D : YoungDiagram} (h : D.colLen 0 ≤ 1) :
    D = YoungDiagram.horizontal (D.rowLen 0) ∧ D.card = D.rowLen 0 := by
  have hrow_succ : ∀ r : ℕ, D.rowLen (r + 1) = 0 := fun r ↦ by
    by_contra hne
    have hlt := YoungDiagram.mem_iff_lt_colLen.mp
      (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne) : (r + 1, 0) ∈ D)
    omega
  have heq : D = YoungDiagram.horizontal (D.rowLen 0) := by
    ext c; rcases c with ⟨r, c⟩
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
      YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
    rcases r with _ | r
    · rw [YoungDiagram.rowLen_horizontal_zero]
    · rw [hrow_succ r, YoungDiagram.rowLen_horizontal_succ]
  refine ⟨heq, ?_⟩; conv_lhs => rw [heq]
  have hcells : (YoungDiagram.horizontal (D.rowLen 0)).cells =
      (Finset.range (D.rowLen 0)).map ⟨fun c ↦ (0, c), fun _ _ h' ↦ (Prod.mk.inj h').2⟩ := by
    ext ⟨r, c⟩
    simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, mem_map, mem_range]
    rcases r with _ | r
    · rw [YoungDiagram.rowLen_horizontal_zero]
      exact ⟨fun hc ↦ ⟨c, hc, rfl⟩, fun ⟨c', hc', he⟩ ↦ (Prod.mk.inj he).2 ▸ hc'⟩
    · rw [YoungDiagram.rowLen_horizontal_succ]
      exact ⟨fun hc ↦ (Nat.not_lt_zero _ hc).elim,
        fun ⟨_, _, he⟩ ↦ (Nat.succ_ne_zero r (Prod.mk.inj he).1.symm).elim⟩
  change (YoungDiagram.horizontal (D.rowLen 0)).cells.card = D.rowLen 0
  rw [hcells, card_map, card_range]

private theorem ofPartition_default_zero :
    ofPartition (default : (0 : ℕ).Partition) = ⊥ :=
  eq_bot_iff.mpr (YoungDiagram.le_of_forall_rowLen_le fun _ ↦ by simp)

private theorem transpose_bot : (⊥ : YoungDiagram).transpose = ⊥ := by
  ext; simp

private theorem card_bot : (⊥ : YoungDiagram).card = 0 :=
  (eq_horizontal_of_colLen_le_one (by simp)).2.trans (YoungDiagram.rowLen_bot 0)

private theorem card_horizontal (n : ℕ) : (YoungDiagram.horizontal n).card = n := by
  have hcol : (YoungDiagram.horizontal n).colLen 0 ≤ 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [YoungDiagram.colLen_horizontal_of_lt hn]
  exact (eq_horizontal_of_colLen_le_one hcol).2.trans (YoungDiagram.rowLen_horizontal_zero n)

private theorem ofPartition_indiscrete_four :
    ofPartition (Nat.Partition.indiscrete 4) = YoungDiagram.horizontal 4 := by
  have hcol : (ofPartition (Nat.Partition.indiscrete 4)).colLen 0 ≤ 1 :=
    YoungDiagram.colLen_ofPartition_indiscrete_le_one 4
  obtain ⟨heq, hcard⟩ := eq_horizontal_of_colLen_le_one hcol
  rw [YoungDiagram.card_ofPartition] at hcard
  rwa [← hcard] at heq

private theorem H2_isRimHook :
    (YoungDiagram.horizontal 2).IsRimHook ⊥ ∧
      (YoungDiagram.horizontal 2).rimHookRows ⊥ = Finset.Icc 0 0 := by
  have hsub : (YoungDiagram.horizontal 2).rimHookRows ⊥ = Finset.Icc 0 0 := by
    ext r; rw [YoungDiagram.mem_rimHookRows, Finset.mem_Icc]
    rcases r with _ | r <;>
      simp [YoungDiagram.rowLen_horizontal_zero, YoungDiagram.rowLen_horizontal_succ]
  refine ⟨YoungDiagram.isRimHook_of_forall bot_le (fun h ↦ by
      have := congrArg (fun D ↦ D.rowLen 0) h; simp at this)
    (by
      have hs : {i | (⊥ : YoungDiagram).rowLen i < (YoungDiagram.horizontal 2).rowLen i} =
          Set.Icc 0 0 := by
        ext i; rcases i with _ | i <;>
          simp [YoungDiagram.rowLen_horizontal_zero, YoungDiagram.rowLen_horizontal_succ]
      rw [hs]; exact Set.ordConnected_Icc)
    (fun _ _ _ _ hij1 ↦ by
      have := YoungDiagram.mem_iff_lt_rowLen.mp hij1
      simp [YoungDiagram.rowLen_horizontal_succ] at this)
    (fun _ _ hi2 ↦ by simp [YoungDiagram.rowLen_horizontal_succ] at hi2), hsub⟩

private theorem H4_isRimHook :
    (YoungDiagram.horizontal 4).IsRimHook (YoungDiagram.horizontal 2) ∧
      (YoungDiagram.horizontal 4).rimHookRows (YoungDiagram.horizontal 2) = Finset.Icc 0 0 := by
  have hle24 : YoungDiagram.horizontal 2 ≤ YoungDiagram.horizontal 4 :=
    YoungDiagram.le_of_forall_rowLen_le fun r ↦ by rcases r with _ | r <;> simp
  have hsub : (YoungDiagram.horizontal 4).rimHookRows (YoungDiagram.horizontal 2) =
      Finset.Icc 0 0 := by
    ext r; rw [YoungDiagram.mem_rimHookRows, Finset.mem_Icc]
    rcases r with _ | r <;> simp
  refine ⟨YoungDiagram.isRimHook_of_forall hle24 (fun h ↦ by
      have := congrArg (fun D ↦ D.rowLen 0) h; simp at this)
    (by
      have hs : {i | (YoungDiagram.horizontal 2).rowLen i <
            (YoungDiagram.horizontal 4).rowLen i} = Set.Icc 0 0 := by
        ext i; rcases i with _ | i <;>
          simp [YoungDiagram.rowLen_horizontal_zero, YoungDiagram.rowLen_horizontal_succ]
      rw [hs]; exact Set.ordConnected_Icc)
    (fun _ _ _ _ hij1 ↦ by
      have := YoungDiagram.mem_iff_lt_rowLen.mp hij1
      simp [YoungDiagram.rowLen_horizontal_succ] at this)
    (fun _ _ hi2 ↦ by simp [YoungDiagram.rowLen_horizontal_succ] at hi2), hsub⟩

private theorem topRightCell_H2_bot :
    rimHookTopRightCell (YoungDiagram.horizontal 2) ⊥ = (0, 1) := by
  rw [rimHookTopRightCell_eq_of_rimHookRows_eq_Icc H2_isRimHook.1 H2_isRimHook.2,
    YoungDiagram.rowLen_horizontal_zero]

private theorem topRightCell_H4_H2 :
    rimHookTopRightCell (YoungDiagram.horizontal 4) (YoungDiagram.horizontal 2) = (0, 3) := by
  rw [rimHookTopRightCell_eq_of_rimHookRows_eq_Icc H4_isRimHook.1 H4_isRimHook.2,
    YoungDiagram.rowLen_horizontal_zero]

private theorem isTopJustifiedRimHook_H2_bot :
    IsTopJustifiedRimHook 2 ⊥ ⊥ (YoungDiagram.horizontal 2) :=
  (isTopJustifiedRimHook_iff 2 ⊥ ⊥ (YoungDiagram.horizontal 2)).mpr
    ⟨H2_isRimHook.1, by rw [card_horizontal, card_bot], rfl⟩

private theorem isTopJustifiedRimHook_H4_H2 :
    IsTopJustifiedRimHook 2 ⊥ (YoungDiagram.horizontal 2) (YoungDiagram.horizontal 4) := by
  rw [isTopJustifiedRimHook_iff, topRightCell_H4_H2]
  refine ⟨H4_isRimHook.1, by rw [card_horizontal, card_horizontal], ?_⟩
  have hnot : (0, 3) ∉ YoungDiagram.horizontal 2 := by
    rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.rowLen_horizontal_zero]; omega
  have hcol0 : (YoungDiagram.horizontal 2).colLen 3 = 0 :=
    Nat.eq_zero_of_le_zero (not_lt.mp (mt YoungDiagram.mem_iff_lt_colLen.mpr hnot))
  simp [hcol0]

private theorem isTopJustifiedChain_two_two :
    IsTopJustifiedChain 2 ⊥ (ofPartition (Nat.Partition.indiscrete 4)) ⊥
      [YoungDiagram.horizontal 2, ofPartition (Nat.Partition.indiscrete 4)] := by
  rw [ofPartition_indiscrete_four, isTopJustifiedChain_cons, isTopJustifiedChain_cons,
    isTopJustifiedChain_nil]
  refine ⟨isTopJustifiedRimHook_H2_bot, ?_, isTopJustifiedRimHook_H4_H2, by simp, rfl⟩
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq']
  rw [rimHookEndContent_def, rimHookEndContent_def, topRightCell_H2_bot, topRightCell_H4_H2,
    YoungDiagram.cellContent_mk, YoungDiagram.cellContent_mk]
  decide

private def twoTwoTopChain :
    TopJustifiedRibbonChain 2 2 ⊥ (ofPartition (Nat.Partition.indiscrete 4)) :=
  ⟨[YoungDiagram.horizontal 2, ofPartition (Nat.Partition.indiscrete 4)], rfl,
    isTopJustifiedChain_two_two⟩

private theorem twoTwoTopChain_totalHeight : twoTwoTopChain.totalHeight = 0 := by
  rw [TopJustifiedRibbonChain.totalHeight_def]
  simp only [twoTwoTopChain, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  rw [ofPartition_indiscrete_four, YoungDiagram.rimHookHeight_eq_sub H2_isRimHook.2,
    YoungDiagram.rimHookHeight_eq_sub H4_isRimHook.2]
  rfl

private theorem topJustified_two_two_unique
    (Θ : TopJustifiedRibbonChain 2 2 ⊥ (ofPartition (Nat.Partition.indiscrete 4))) :
    Θ = twoTwoTopChain := by
  rcases Θ with ⟨ds, hlen, hch⟩
  obtain ⟨d₁, d₂, rfl⟩ := List.length_eq_two.mp hlen
  rw [isTopJustifiedChain_cons, isTopJustifiedChain_cons, isTopJustifiedChain_nil] at hch
  obtain ⟨hs1, _, hs2, _, rfl⟩ := hch
  have hd₁_le : d₁ ≤ ofPartition (Nat.Partition.indiscrete 4) :=
    ((isTopJustifiedRimHook_iff _ _ _ _).mp hs2).1.le
  have hd₁_col : d₁.colLen 0 ≤ 1 :=
    (YoungDiagram.colLen_le_of_le hd₁_le 0).trans
      (YoungDiagram.colLen_ofPartition_indiscrete_le_one 4)
  obtain ⟨hd₁_eq, hd₁_card⟩ := eq_horizontal_of_colLen_le_one hd₁_col
  have hc1 := ((isTopJustifiedRimHook_iff _ _ _ _).mp hs1).2.1
  rw [card_bot, zero_add] at hc1
  have hd₁_H₂ : d₁ = YoungDiagram.horizontal 2 := by rw [hd₁_eq, ← hd₁_card, hc1]
  exact Subtype.ext (by simp [twoTwoTopChain, hd₁_H₂])

private theorem card_topJustified_two_two_L4 :
    Fintype.card
        (TopJustifiedRibbonChain 2 2 (ofPartition (default : (0 : ℕ).Partition))
          (ofPartition (Nat.Partition.indiscrete 4))) = 1 := by
  rw [ofPartition_default_zero]
  exact Fintype.card_eq_one_iff.mpr ⟨twoTwoTopChain, topJustified_two_two_unique⟩

private theorem hProd_coeff_L4 :
    (stableSchurBasis ℤ (0 + 2 * 2)).repr
        (((plethysmPsum ℤ 2 (by decide : 1 ≤ 2) (DirectSum.of _ 2 (stableHsymm ℤ 2)) *
          DirectSum.of _ 0 (stableSchur ℤ (default : (0 : ℕ).Partition))) :
          SymmetricFunction ℤ) (0 + 2 * 2))
        (Nat.Partition.indiscrete 4) = 1 := by
  rw [schurCoeff_plethysmPsum_hsymm_mul_schur (by decide : 1 ≤ 2) 0 2 default
    (Nat.Partition.indiscrete 4)]
  have htr :
      ∑ Θ : TopJustifiedRibbonChain 2 2 (ofPartition (default : (0 : ℕ).Partition))
          (ofPartition (Nat.Partition.indiscrete 4)), (-1 : ℤ) ^ Θ.totalHeight =
        ∑ Θ : TopJustifiedRibbonChain 2 2 ⊥ (ofPartition (Nat.Partition.indiscrete 4)),
          (-1 : ℤ) ^ Θ.totalHeight := by
    rw [ofPartition_default_zero]
  rw [htr]
  have : Subsingleton (TopJustifiedRibbonChain 2 2 ⊥ (ofPartition (Nat.Partition.indiscrete 4))) :=
    ⟨fun a b ↦ (topJustified_two_two_unique a).trans (topJustified_two_two_unique b).symm⟩
  rw [Fintype.sum_subsingleton _ twoTwoTopChain, twoTwoTopChain_totalHeight, pow_zero]

private theorem card_leftJustified_two_two_V4 :
    Fintype.card
        (LeftJustifiedRibbonChain 2 2 (ofPartition (default : (0 : ℕ).Partition))
          (ofPartition (TauCeti.Nat.Partition.ones 4))) = 1 := by
  have hV₄_tr : ofPartition (TauCeti.Nat.Partition.ones 4) =
      (ofPartition (Nat.Partition.indiscrete 4)).transpose := by
    rw [← TauCeti.conjugate_indiscrete 4, YoungDiagram.ofPartition_conjugate]
  rw [ofPartition_default_zero, hV₄_tr, ← transpose_bot,
    ← Fintype.card_congr (topJustifiedRibbonChainEquivLeftJustifiedTranspose 2 2 ⊥
      (ofPartition (Nat.Partition.indiscrete 4)))]
  exact Fintype.card_eq_one_iff.mpr ⟨twoTwoTopChain, topJustified_two_two_unique⟩

private theorem eProd_coeff_V4 :
    (stableSchurBasis ℤ (0 + 2 * 2)).repr
        (((plethysmPsum ℤ 2 (by decide : 1 ≤ 2) (DirectSum.of _ 2 (stableEsymm ℤ 2)) *
          DirectSum.of _ 0 (stableSchur ℤ (default : (0 : ℕ).Partition))) :
          SymmetricFunction ℤ) (0 + 2 * 2))
        (TauCeti.Nat.Partition.ones 4) = 1 := by
  have hconj := schurCoeff_plethysmPsum_hsymm_mul_schur_conjugate (R := ℤ)
    (by decide : 1 ≤ 2) 0 2 (default : (0 : ℕ).Partition) (Nat.Partition.indiscrete 4)
  have hμ₀_conj : (default : (0 : ℕ).Partition).conjugate = default := Subsingleton.elim _ _
  rw [hμ₀_conj, TauCeti.conjugate_indiscrete 4] at hconj
  change (stableSchurBasis ℤ (0 + 2 * 2)).repr
      (((plethysmPsum ℤ 2 (by decide : 1 ≤ 2) (DirectSum.of _ 2 (stableHsymm ℤ 2)) *
        DirectSum.of _ 0 (stableSchur ℤ (default : (0 : ℕ).Partition))) :
        SymmetricFunction ℤ) (0 + 2 * 2))
      (Nat.Partition.indiscrete 4) =
    (-1 : ℤ) ^ (2 * (2 - 1)) *
      (stableSchurBasis ℤ (0 + 2 * 2)).repr
        (((plethysmPsum ℤ 2 (by decide : 1 ≤ 2) (DirectSum.of _ 2 (stableEsymm ℤ 2)) *
          DirectSum.of _ 0 (stableSchur ℤ (default : (0 : ℕ).Partition))) :
          SymmetricFunction ℤ) (0 + 2 * 2))
        (TauCeti.Nat.Partition.ones 4) at hconj
  rw [hProd_coeff_L4] at hconj
  omega

private theorem isEmpty_leftJustified_two_two_L4 :
    IsEmpty (LeftJustifiedRibbonChain 2 2 ⊥ (ofPartition (Nat.Partition.indiscrete 4))) :=
  ⟨fun Θ ↦ by
    rcases Θ with ⟨ds, hlen, hch⟩
    obtain ⟨d₁, d₂, rfl⟩ := List.length_eq_two.mp hlen
    rw [isLeftJustifiedChain_cons, isLeftJustifiedChain_cons, isLeftJustifiedChain_nil] at hch
    obtain ⟨hs1, _, hs2, _, rfl⟩ := hch
    obtain ⟨_, hc1, _⟩ := (isLeftJustifiedRimHook_iff _ _ _ _).mp hs1
    obtain ⟨hr2, _, hrow2⟩ := (isLeftJustifiedRimHook_iff _ _ _ _).mp hs2
    have hL₄_col : (ofPartition (Nat.Partition.indiscrete 4)).colLen 0 ≤ 1 :=
      YoungDiagram.colLen_ofPartition_indiscrete_le_one 4
    have hd₁_col : d₁.colLen 0 ≤ 1 :=
      (YoungDiagram.colLen_le_of_le hr2.le 0).trans hL₄_col
    obtain ⟨_, hd₁_card⟩ := eq_horizontal_of_colLen_le_one hd₁_col
    have hb0 : rimHookBottomRow (ofPartition (Nat.Partition.indiscrete 4)) d₁ = 0 := by
      obtain ⟨_, b, _, hab⟩ := hr2.exists_rimHookRows_eq_Icc
      have hb_lt := hr2.lt_colLen_of_rimHookRows_eq_Icc hab
      have hb_zero : b = 0 := by omega
      rw [rimHookBottomRow_eq_of_rimHookRows_eq_Icc hr2 hab, hb_zero]
    rw [hb0, YoungDiagram.rowLen_bot] at hrow2
    rw [card_bot, zero_add] at hc1
    omega⟩

private theorem card_leftJustified_two_two_L4 :
    Fintype.card
        (LeftJustifiedRibbonChain 2 2 (ofPartition (default : (0 : ℕ).Partition))
          (ofPartition (Nat.Partition.indiscrete 4))) = 0 := by
  rw [ofPartition_default_zero]
  exact Fintype.card_eq_zero_iff.mpr isEmpty_leftJustified_two_two_L4

private theorem eProd_coeff_L4 :
    (stableSchurBasis ℤ (0 + 2 * 2)).repr
        (((plethysmPsum ℤ 2 (by decide : 1 ≤ 2) (DirectSum.of _ 2 (stableEsymm ℤ 2)) *
          DirectSum.of _ 0 (stableSchur ℤ (default : (0 : ℕ).Partition))) :
          SymmetricFunction ℤ) (0 + 2 * 2))
        (Nat.Partition.indiscrete 4) = 0 := by
  rw [schurCoeff_plethysmPsum_esymm_mul_schur (by decide : 1 ≤ 2) 0 2 default
    (Nat.Partition.indiscrete 4)]
  have htr :
      ∑ Θ : LeftJustifiedRibbonChain 2 2 (ofPartition (default : (0 : ℕ).Partition))
          (ofPartition (Nat.Partition.indiscrete 4)), (-1 : ℤ) ^ Θ.totalHeight =
        ∑ Θ : LeftJustifiedRibbonChain 2 2 ⊥ (ofPartition (Nat.Partition.indiscrete 4)),
          (-1 : ℤ) ^ Θ.totalHeight := by
    rw [ofPartition_default_zero]
  rw [htr]
  have : IsEmpty (LeftJustifiedRibbonChain 2 2 ⊥ (ofPartition (Nat.Partition.indiscrete 4))) :=
    isEmpty_leftJustified_two_two_L4
  exact Fintype.sum_empty _

/-- **Concrete $n = 2, k = 2$ non-vacuity verification**: on $\mu = \varnothing$,
1. `TopJustifiedRibbonChain 2 2 ⊥ (ofPartition (Nat.Partition.indiscrete 4))` has cardinality `1`
   and `[s_{(4)}]\bigl((h_2 \circ p_2) s_\varnothing\bigr) = 1`;
2. `LeftJustifiedRibbonChain 2 2 ⊥ (ofPartition (TauCeti.Nat.Partition.ones 4))` has cardinality
   `1` and `[s_{(1,1,1,1)}]\bigl((e_2 \circ p_2) s_\varnothing\bigr) = 1`;
3. `LeftJustifiedRibbonChain 2 2 ⊥ (ofPartition (Nat.Partition.indiscrete 4))` is empty and
   `[s_{(4)}]\bigl((e_2 \circ p_2) s_\varnothing\bigr) = 0`. -/
theorem plethysmPsum_two_two_bot_nonvacuity :
    let μ₀ : (0 : ℕ).Partition := default
    let L₄ := Nat.Partition.indiscrete 4
    let V₄ := TauCeti.Nat.Partition.ones 4
    let eProd := plethysmPsum ℤ 2 (by decide : 1 ≤ 2) (DirectSum.of _ 2 (stableEsymm ℤ 2)) *
      DirectSum.of _ 0 (stableSchur ℤ μ₀)
    let hProd := plethysmPsum ℤ 2 (by decide : 1 ≤ 2) (DirectSum.of _ 2 (stableHsymm ℤ 2)) *
      DirectSum.of _ 0 (stableSchur ℤ μ₀)
    Fintype.card (TopJustifiedRibbonChain 2 2 (ofPartition μ₀) (ofPartition L₄)) = 1 ∧
      (stableSchurBasis ℤ (0 + 2 * 2)).repr (hProd (0 + 2 * 2)) L₄ = 1 ∧
      Fintype.card (LeftJustifiedRibbonChain 2 2 (ofPartition μ₀) (ofPartition V₄)) = 1 ∧
      (stableSchurBasis ℤ (0 + 2 * 2)).repr (eProd (0 + 2 * 2)) V₄ = 1 ∧
      Fintype.card (LeftJustifiedRibbonChain 2 2 (ofPartition μ₀) (ofPartition L₄)) = 0 ∧
      (stableSchurBasis ℤ (0 + 2 * 2)).repr (eProd (0 + 2 * 2)) L₄ = 0 :=
  ⟨card_topJustified_two_two_L4, hProd_coeff_L4, card_leftJustified_two_two_V4,
    eProd_coeff_V4, card_leftJustified_two_two_L4, eProd_coeff_L4⟩

end NonVacuity

end Papers.arxiv_2509_16872

end
