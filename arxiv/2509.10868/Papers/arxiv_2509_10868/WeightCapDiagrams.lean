module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian M. Musson, "Catalan numbers and a
   conjecture on the maximum composition length of a Kac module", arXiv:2509.10868,
   https://arxiv.org/abs/2509.10868. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Int.Interval
public import TauCeti.Combinatorics.PlanarMatching.DyckWord

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weight Diagrams, Cap Diagrams, and Matching Sets

This module formalizes the foundational combinatorial objects of Ian M. Musson,
*Catalan numbers and a conjecture on the maximum composition length of a Kac module*
(`arXiv:2509.10868`, Section 1):

* `WeightFn`: finitely supported weight functions `f : ℤ → Bool` (`true` for `×`, `false` for `·`),
  together with degree of atypicality `atypicality f` (`#f`), rank subtypes `WeightFn.OfRank r`
  (`F_r`), shift equivalence `WeightFn.ShiftEq`, the standard alternating weight
  `WeightFn.standardWeight r` (`p = (2, 4, ..., 2r)`), and the Kostant weight
  `WeightFn.kostantWeight r` (`q = (1, 2, ..., r)`).
* `Cap` and `CapDiagram`: finite collections of noncrossing upper-semicircular arcs `(b, e)` on `ℤ`
  with disjoint endpoints and no uncovered interior integer points.
* `capDiagramOfWeight`: the right-to-left greedy cap diagram `D_{cap}(f)` associated to `f`, and
  its equivalence `weightOfRankEquivCapDiagram` with rank-`r` cap diagrams.
* `matchingSet`: the finite set `♭ f` of rank-`r` weights whose cap diagrams match `D_{wt}(f)`.
* `catalan_succ_one_indexed` and `boundedPlanarMatchingEquiv`: the 1-indexed Catalan recurrence
  `C_{r+1} = ∑_{i=1}^{r+1} C_{r+1-i} C_{i-1}` and the bounded Catalan bijection (`Remark 1.2`).

## Source correspondence

* Definition 1.1 & Equation `(1.4)`: `catalan`, `catalan_succ_one_indexed`.
* Remark 1.2: `boundedPlanarMatchingEquiv`, `card_boundedPlanarMatching`.
* Subsection 1.3: `WeightFn`, `WeightFn.ShiftEq`, `Cap`, `CapDiagram`,
  `capDiagramOfWeight`, `CapDiagram.Matches`, `matchingSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_10868

open Finset

/-! ### Weight functions and shift equivalence -/

/-- A finitely supported weight function `f : ℤ → {×, ·}`, encoded with `true` for `×` and
`false` for `·`. -/
@[ext]
structure WeightFn where
  /-- The indicator function on `ℤ` (`true` denotes `×`, `false` denotes `·`). -/
  toFun : ℤ → Bool
  /-- Only finitely many integers carry the symbol `×`. -/
  finite_supp : Set.Finite {a : ℤ | toFun a = true}

instance : CoeFun WeightFn (fun _ => ℤ → Bool) := ⟨WeightFn.toFun⟩

namespace WeightFn

@[simp]
theorem coe_mk (f : ℤ → Bool) (hf : Set.Finite {a : ℤ | f a = true}) (x : ℤ) :
    (⟨f, hf⟩ : WeightFn) x = f x := by rfl

/-- The finite support `f⁻¹(×)` as a `Finset ℤ`. -/
noncomputable def supp (f : WeightFn) : Finset ℤ :=
  f.finite_supp.toFinset

@[simp]
theorem mem_supp {f : WeightFn} {a : ℤ} : a ∈ f.supp ↔ f a = true := by
  simp [supp]

/-- Construct a weight function from a finite set of `×`-positions. -/
def ofFinset (s : Finset ℤ) : WeightFn where
  toFun a := decide (a ∈ s)
  finite_supp := by
    convert s.finite_toSet using 1
    ext a
    simp

@[simp]
theorem ofFinset_apply (s : Finset ℤ) (a : ℤ) : ofFinset s a = decide (a ∈ s) := by rfl

@[simp]
theorem supp_ofFinset (s : Finset ℤ) : (ofFinset s).supp = s := by
  ext a
  simp

@[simp]
theorem ofFinset_supp (f : WeightFn) : ofFinset f.supp = f := by
  ext a
  simp

/-- Equivalence between finitely supported weight functions and finite subsets of `ℤ`. -/
noncomputable def equivFinset : WeightFn ≃ Finset ℤ where
  toFun := supp
  invFun := ofFinset
  left_inv := ofFinset_supp
  right_inv := supp_ofFinset

/-- The degree of atypicality `#f = |f⁻¹(×)|`. -/
noncomputable def atypicality (f : WeightFn) : ℕ :=
  f.supp.card

theorem atypicality_def (f : WeightFn) : f.atypicality = f.supp.card := by rfl

@[simp]
theorem atypicality_ofFinset (s : Finset ℤ) : (ofFinset s).atypicality = s.card := by
  simp [atypicality]

/-- The set `F_r` of weight functions with degree of atypicality `r`. -/
abbrev OfRank (r : ℕ) : Type :=
  {f : WeightFn // f.atypicality = r}

/-- The `(k + 1)`-st smallest `×`-coordinate `a_{k+1}` of `f`, for `k : Fin f.atypicality`. -/
noncomputable def kthCross (f : WeightFn) (k : Fin f.atypicality) : ℤ :=
  (f.supp.orderEmbOfFin rfl) k

theorem kthCross_strictMono (f : WeightFn) : StrictMono f.kthCross :=
  (f.supp.orderEmbOfFin rfl).strictMono

theorem kthCross_mem_supp (f : WeightFn) (k : Fin f.atypicality) : f.kthCross k ∈ f.supp :=
  Finset.orderEmbOfFin_mem f.supp rfl k

private theorem kthCross_eq_orderEmbOfFin {f : WeightFn} {n : ℕ} (h : f.supp.card = n)
    (k : Fin f.atypicality) :
    f.kthCross k = f.supp.orderEmbOfFin h (k.cast (f.atypicality_def.trans h)) := by
  simp only [kthCross]
  exact (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff).mpr rfl

theorem kthCross_eq_of_strictMono {f : WeightFn} {n : ℕ} (hn : f.atypicality = n)
    {g : Fin n → ℤ} (hg_mem : ∀ i, g i ∈ f.supp) (hg_mono : StrictMono g)
    (k : Fin f.atypicality) : f.kthCross k = g (k.cast hn) := by
  have hcard : f.supp.card = n := f.atypicality_def.symm.trans hn
  have huniq : g = f.supp.orderEmbOfFin hcard :=
    Finset.orderEmbOfFin_unique hcard hg_mem hg_mono
  rw [kthCross_eq_orderEmbOfFin hcard k, ← huniq]

theorem mem_supp_iff_exists_kthCross {f : WeightFn} {x : ℤ} :
    x ∈ f.supp ↔ ∃ k : Fin f.atypicality, f.kthCross k = x := by
  constructor
  · intro hx
    obtain ⟨k, hk⟩ := (f.supp.orderIsoOfFin rfl).surjective ⟨x, hx⟩
    exact ⟨k, congrArg Subtype.val hk⟩
  · rintro ⟨k, rfl⟩
    exact f.kthCross_mem_supp k

/-- The leftmost `×`-coordinate `a_1` of `f` when `#f > 0`. -/
noncomputable def minCross (f : WeightFn) (hr : 0 < f.atypicality) : ℤ :=
  f.kthCross ⟨0, hr⟩

/-- The rightmost `×`-coordinate `a_r` of `f` when `#f > 0`. -/
noncomputable def maxCross (f : WeightFn) (hr : 0 < f.atypicality) : ℤ :=
  f.kthCross ⟨f.atypicality - 1, Nat.sub_lt hr Nat.one_pos⟩

theorem minCross_mem_supp (f : WeightFn) (hr : 0 < f.atypicality) : f.minCross hr ∈ f.supp :=
  f.kthCross_mem_supp _

theorem maxCross_mem_supp (f : WeightFn) (hr : 0 < f.atypicality) : f.maxCross hr ∈ f.supp :=
  f.kthCross_mem_supp _

theorem minCross_eq_min' (f : WeightFn) (hr : 0 < f.atypicality) :
    f.minCross hr = f.supp.min' (Finset.card_pos.mp (f.atypicality_def ▸ hr)) := by
  have hmem : f.minCross hr ∈ f.supp := f.kthCross_mem_supp _
  refine le_antisymm ?_ (Finset.min'_le _ _ hmem)
  refine Finset.le_min' _ _ _ fun x hx => ?_
  obtain ⟨k, rfl⟩ := mem_supp_iff_exists_kthCross.mp hx
  exact f.kthCross_strictMono.monotone (Fin.le_def.mpr (Nat.zero_le k.1))

theorem maxCross_eq_max' (f : WeightFn) (hr : 0 < f.atypicality) :
    f.maxCross hr = f.supp.max' (Finset.card_pos.mp (f.atypicality_def ▸ hr)) := by
  have hmem : f.maxCross hr ∈ f.supp := f.kthCross_mem_supp _
  refine le_antisymm (Finset.le_max' _ _ hmem) ?_
  refine Finset.max'_le _ _ _ fun x hx => ?_
  obtain ⟨k, rfl⟩ := mem_supp_iff_exists_kthCross.mp hx
  exact f.kthCross_strictMono.monotone (Fin.le_def.mpr (Nat.le_sub_one_of_lt k.isLt))

theorem minCross_le_of_mem_supp {f : WeightFn} (hr : 0 < f.atypicality) {x : ℤ}
    (hx : x ∈ f.supp) : f.minCross hr ≤ x := by
  rw [minCross_eq_min']
  exact Finset.min'_le _ _ hx

theorem le_maxCross_of_mem_supp {f : WeightFn} (hr : 0 < f.atypicality) {x : ℤ}
    (hx : x ∈ f.supp) : x ≤ f.maxCross hr := by
  rw [maxCross_eq_max']
  exact Finset.le_max' _ _ hx

/-- Translate a weight function by `c : ℤ`, sending `x ↦ f (x - c)`. -/
def shift (c : ℤ) (f : WeightFn) : WeightFn where
  toFun x := f (x - c)
  finite_supp := by
    refine (f.finite_supp.image (fun y => y + c)).subset ?_
    intro x hx
    exact ⟨x - c, hx, sub_add_cancel x c⟩

@[simp]
theorem shift_apply (c : ℤ) (f : WeightFn) (x : ℤ) : f.shift c x = f (x - c) := by rfl

@[simp]
theorem shift_zero (f : WeightFn) : f.shift 0 = f := by
  ext x
  simp

@[simp]
theorem shift_shift (c₁ c₂ : ℤ) (f : WeightFn) :
    (f.shift c₁).shift c₂ = f.shift (c₁ + c₂) := by
  ext x
  simp [sub_sub, add_comm]

theorem supp_shift (c : ℤ) (f : WeightFn) :
    (f.shift c).supp = f.supp.map ⟨(· + c), add_left_injective c⟩ := by
  ext x
  simp only [mem_supp, shift_apply, mem_map, Function.Embedding.coeFn_mk]
  constructor
  · intro hx
    exact ⟨x - c, hx, sub_add_cancel x c⟩
  · rintro ⟨y, hy, rfl⟩
    simpa using hy

@[simp]
theorem atypicality_shift (c : ℤ) (f : WeightFn) : (f.shift c).atypicality = f.atypicality := by
  simp [atypicality, supp_shift]

theorem kthCross_shift (c : ℤ) (f : WeightFn) (k : Fin (f.shift c).atypicality) :
    (f.shift c).kthCross k = f.kthCross (k.cast (atypicality_shift c f)) + c := by
  refine kthCross_eq_of_strictMono (atypicality_shift c f) (g := fun i => f.kthCross i + c)
    (fun i => ?_) (fun a b hab => by simpa using f.kthCross_strictMono hab) k
  rw [supp_shift, Finset.mem_map]
  exact ⟨f.kthCross i, f.kthCross_mem_supp i, rfl⟩

/-- Two weight functions are equal up to shift if one is a translation of the other. -/
def ShiftEq (f g : WeightFn) : Prop :=
  ∃ c : ℤ, g = f.shift c

theorem shiftEq_def (f g : WeightFn) : ShiftEq f g = ∃ c : ℤ, g = f.shift c := by rfl

@[refl]
theorem shiftEq_refl (f : WeightFn) : ShiftEq f f :=
  ⟨0, by simp⟩

@[symm]
theorem shiftEq_symm {f g : WeightFn} (h : ShiftEq f g) : ShiftEq g f := by
  obtain ⟨c, rfl⟩ := h
  refine ⟨-c, ?_⟩
  simp

@[trans]
theorem shiftEq_trans {f g h : WeightFn} (h₁ : ShiftEq f g) (h₂ : ShiftEq g h) : ShiftEq f h := by
  obtain ⟨c₁, rfl⟩ := h₁
  obtain ⟨c₂, rfl⟩ := h₂
  exact ⟨c₁ + c₂, by simp⟩

theorem shiftEq_iff_kthCross {f g : WeightFn} :
    ShiftEq f g ↔ ∃ h : f.atypicality = g.atypicality, ∃ c : ℤ,
      ∀ k : Fin f.atypicality, g.kthCross (k.cast h) - f.kthCross k = c := by
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨(atypicality_shift c f).symm, c, fun k => ?_⟩
    rw [kthCross_shift]
    simp
  · rintro ⟨h, c, hc⟩
    refine ⟨c, ?_⟩
    ext x
    rw [Bool.eq_iff_iff, ← mem_supp, ← mem_supp]
    constructor <;> intro hx
    · obtain ⟨k, rfl⟩ := mem_supp_iff_exists_kthCross.mp hx
      have hsub := hc (k.cast h.symm)
      have hk : (k.cast h.symm).cast h = k := Fin.ext rfl
      rw [hk] at hsub
      rw [supp_shift, Finset.mem_map]
      exact ⟨f.kthCross (k.cast h.symm), f.kthCross_mem_supp _, by dsimp; omega⟩
    · rw [supp_shift, Finset.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨k, rfl⟩ := mem_supp_iff_exists_kthCross.mp hy
      have hsub := hc k
      have hmem := g.kthCross_mem_supp (k.cast h)
      have heq : f.kthCross k + c = g.kthCross (k.cast h) := by omega
      simp only [Function.Embedding.coeFn_mk]
      rwa [heq]

/-- The alternating standard weight `p = (2, 4, ..., 2r)` maximizing `|♭ f|`. -/
def standardWeight (r : ℕ) : WeightFn :=
  ofFinset ((Finset.range r).image (fun k : ℕ => (2 * (k + 1) : ℤ)))

theorem mem_supp_standardWeight (r : ℕ) (x : ℤ) :
    x ∈ (standardWeight r).supp ↔ ∃ k < r, (2 * (k + 1) : ℤ) = x := by
  simp [standardWeight]

theorem standardWeight_eq_true (r : ℕ) (x : ℤ) :
    standardWeight r x = true ↔ ∃ k < r, (2 * (k + 1) : ℤ) = x :=
  (mem_supp).symm.trans (mem_supp_standardWeight r x)

@[simp]
theorem atypicality_standardWeight (r : ℕ) : (standardWeight r).atypicality = r := by
  rw [standardWeight, atypicality_ofFinset, Finset.card_image_of_injective, Finset.card_range]
  intro a b h
  dsimp at h
  omega

theorem kthCross_standardWeight (r : ℕ) (k : Fin (standardWeight r).atypicality) :
    (standardWeight r).kthCross k = 2 * ((k : ℤ) + 1) := by
  refine kthCross_eq_of_strictMono (atypicality_standardWeight r)
    (g := fun i : Fin r => 2 * ((i : ℤ) + 1)) (fun i => ?_)
    (fun a b hab => by dsimp; omega) k
  exact (mem_supp_standardWeight r _).mpr ⟨i.1, i.2, rfl⟩

/-- The Kostant weight `q = (1, 2, ..., r)` minimizing `|♭ f|`. -/
def kostantWeight (r : ℕ) : WeightFn :=
  ofFinset ((Finset.range r).image (fun k : ℕ => ((k + 1 : ℕ) : ℤ)))

theorem mem_supp_kostantWeight (r : ℕ) (x : ℤ) :
    x ∈ (kostantWeight r).supp ↔ ∃ k < r, ((k + 1 : ℕ) : ℤ) = x := by
  simp [kostantWeight]

theorem kostantWeight_eq_true (r : ℕ) (x : ℤ) :
    kostantWeight r x = true ↔ ∃ k < r, ((k + 1 : ℕ) : ℤ) = x :=
  (mem_supp).symm.trans (mem_supp_kostantWeight r x)

@[simp]
theorem atypicality_kostantWeight (r : ℕ) : (kostantWeight r).atypicality = r := by
  rw [kostantWeight, atypicality_ofFinset, Finset.card_image_of_injective, Finset.card_range]
  intro a b h
  dsimp at h
  omega

theorem kthCross_kostantWeight (r : ℕ) (k : Fin (kostantWeight r).atypicality) :
    (kostantWeight r).kthCross k = (k : ℤ) + 1 := by
  refine kthCross_eq_of_strictMono (atypicality_kostantWeight r)
    (g := fun i : Fin r => (i : ℤ) + 1) (fun i => ?_)
    (fun a b hab => by dsimp; omega) k
  exact (mem_supp_kostantWeight r _).mpr ⟨i.1, i.2, rfl⟩

end WeightFn

/-! ### Caps and cap diagrams -/

/-- An upper-semicircular arc (cap) joining two integers `b < e`. -/
@[ext]
structure Cap where
  /-- Left endpoint (start) of the cap. -/
  b : ℤ
  /-- Right endpoint (end) of the cap. -/
  e : ℤ
  /-- The start lies strictly to the left of the end. -/
  lt : b < e

instance : DecidableEq Cap := fun c₁ c₂ =>
  if h : c₁.b = c₂.b ∧ c₁.e = c₂.e then
    isTrue (Cap.ext h.1 h.2)
  else
    isFalse (fun heq => h ⟨congrArg Cap.b heq, congrArg Cap.e heq⟩)

namespace Cap

/-- The two-element set `{c.b, c.e}` of endpoints of a cap. -/
def endpoints (c : Cap) : Finset ℤ :=
  {c.b, c.e}

@[simp]
theorem mem_endpoints {c : Cap} {x : ℤ} : x ∈ c.endpoints ↔ x = c.b ∨ x = c.e := by
  simp [endpoints]

/-- Translate a cap by `d : ℤ`. -/
def shift (d : ℤ) (c : Cap) : Cap where
  b := c.b + d
  e := c.e + d
  lt := by have := c.lt; omega

@[simp]
theorem shift_b (d : ℤ) (c : Cap) : (c.shift d).b = c.b + d := by rfl

@[simp]
theorem shift_e (d : ℤ) (c : Cap) : (c.shift d).e = c.e + d := by rfl

@[simp]
theorem shift_zero (c : Cap) : c.shift 0 = c := by
  ext <;> simp

@[simp]
theorem shift_shift (d₁ d₂ : ℤ) (c : Cap) : (c.shift d₁).shift d₂ = c.shift (d₁ + d₂) := by
  ext <;> simp [add_assoc]

end Cap

/-- A finite cap diagram on `ℤ`: a finite set of noncrossing caps with disjoint endpoints such
that every integer strictly inside a cap is an endpoint of some cap in the diagram. -/
@[ext]
structure CapDiagram where
  /-- The finite set of caps. -/
  caps : Finset Cap
  /-- Distinct caps have disjoint endpoints. -/
  disjoint_endpoints : ∀ c₁ ∈ caps, ∀ c₂ ∈ caps, c₁ ≠ c₂ → Disjoint c₁.endpoints c₂.endpoints
  /-- No two caps cross (`c₁.b < c₂.b < c₁.e < c₂.e`). -/
  noncrossing : ∀ c₁ ∈ caps, ∀ c₂ ∈ caps, ¬ (c₁.b < c₂.b ∧ c₂.b < c₁.e ∧ c₁.e < c₂.e)
  /-- Every integer strictly inside a cap is an endpoint of some cap in the diagram. -/
  interior_covered : ∀ c ∈ caps, ∀ x : ℤ, c.b < x → x < c.e →
    ∃ c' ∈ caps, x = c'.b ∨ x = c'.e

namespace CapDiagram

/-- The set of left endpoints (starts) of the caps in `D`. -/
def startSet (D : CapDiagram) : Finset ℤ :=
  D.caps.image Cap.b

/-- The set of right endpoints (ends) of the caps in `D`. -/
def endSet (D : CapDiagram) : Finset ℤ :=
  D.caps.image Cap.e

/-- The set of all endpoints of caps in `D`. -/
def supportSet (D : CapDiagram) : Finset ℤ :=
  D.startSet ∪ D.endSet

@[simp]
theorem mem_startSet {D : CapDiagram} {x : ℤ} : x ∈ D.startSet ↔ ∃ c ∈ D.caps, c.b = x := by
  simp [startSet]

@[simp]
theorem mem_endSet {D : CapDiagram} {x : ℤ} : x ∈ D.endSet ↔ ∃ c ∈ D.caps, c.e = x := by
  simp [endSet]

@[simp]
theorem mem_supportSet {D : CapDiagram} {x : ℤ} :
    x ∈ D.supportSet ↔ ∃ c ∈ D.caps, x = c.b ∨ x = c.e := by
  simp only [supportSet, mem_union, mem_startSet, mem_endSet]
  aesop

theorem b_injOn (D : CapDiagram) : Set.InjOn Cap.b D.caps := by
  intro c₁ hc₁ c₂ hc₂ h
  by_contra hne
  have hdisj := D.disjoint_endpoints c₁ hc₁ c₂ hc₂ hne
  exact Finset.disjoint_left.mp hdisj
    (Cap.mem_endpoints.mpr (Or.inl rfl)) (Cap.mem_endpoints.mpr (Or.inl h))

theorem e_injOn (D : CapDiagram) : Set.InjOn Cap.e D.caps := by
  intro c₁ hc₁ c₂ hc₂ h
  by_contra hne
  have hdisj := D.disjoint_endpoints c₁ hc₁ c₂ hc₂ hne
  exact Finset.disjoint_left.mp hdisj
    (Cap.mem_endpoints.mpr (Or.inr rfl)) (Cap.mem_endpoints.mpr (Or.inr h))

@[simp]
theorem card_startSet (D : CapDiagram) : D.startSet.card = D.caps.card :=
  Finset.card_image_of_injOn D.b_injOn

@[simp]
theorem card_endSet (D : CapDiagram) : D.endSet.card = D.caps.card :=
  Finset.card_image_of_injOn D.e_injOn

theorem disjoint_startSet_endSet (D : CapDiagram) : Disjoint D.startSet D.endSet := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨c₁, hc₁, rfl⟩ := mem_startSet.mp hx₁
  obtain ⟨c₂, hc₂, he⟩ := mem_endSet.mp hx₂
  by_cases hne : c₁ = c₂
  · subst hne; exact (ne_of_lt c₁.lt) he.symm
  · exact Finset.disjoint_left.mp (D.disjoint_endpoints c₁ hc₁ c₂ hc₂ hne)
      (Cap.mem_endpoints.mpr (Or.inl rfl)) (Cap.mem_endpoints.mpr (Or.inr he.symm))

@[simp]
theorem card_supportSet (D : CapDiagram) : D.supportSet.card = 2 * D.caps.card := by
  rw [supportSet, Finset.card_union_of_disjoint D.disjoint_startSet_endSet,
    card_startSet, card_endSet, two_mul]

/-- A cap diagram is uniquely determined by the set of left endpoints of its caps. -/
theorem ext_startSet {D₁ D₂ : CapDiagram} (h : D₁.startSet = D₂.startSet) : D₁ = D₂ := by
  suffices hcaps : D₁.caps = D₂.caps from CapDiagram.ext hcaps
  by_contra hne
  have hsymm : (symmDiff D₁.caps D₂.caps).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    exact hne (Finset.symmDiff_eq_empty.mp hemp)
  obtain ⟨c₀, hc₀_mem, hc₀_max⟩ :=
    Finset.exists_max_image (symmDiff D₁.caps D₂.caps) Cap.b hsymm
  suffices hstep : ∀ (A B : CapDiagram), A.startSet = B.startSet →
      ∀ c ∈ A.caps \ B.caps, (∀ d ∈ symmDiff A.caps B.caps, d.b ≤ c.b) → False by
    rcases Finset.mem_symmDiff.mp hc₀_mem with h1 | h2
    · exact hstep D₁ D₂ h c₀ (Finset.mem_sdiff.mpr h1) hc₀_max
    · exact hstep D₂ D₁ h.symm c₀ (Finset.mem_sdiff.mpr h2)
        (fun d hd => hc₀_max d (by rwa [symmDiff_comm]))
  intro A B hAB c hc hmax
  obtain ⟨hcA, hcB⟩ := Finset.mem_sdiff.mp hc
  have hcb : c.b ∈ B.startSet := hAB ▸ mem_startSet.mpr ⟨c, hcA, rfl⟩
  obtain ⟨c', hc'B, hc'b⟩ := mem_startSet.mp hcb
  have hcc' : c ≠ c' := fun heq => hcB (heq ▸ hc'B)
  have hc'e_ne : c.e ≠ c'.e := fun heq => hcc' (Cap.ext hc'b.symm heq)
  rcases lt_or_gt_of_ne hc'e_ne with hlt | hgt
  · obtain ⟨d, hdB, hd_eq⟩ := B.interior_covered c' hc'B c.e (hc'b ▸ c.lt) hlt
    rcases hd_eq with hdb | hde
    · have hd_not_A : d ∉ A.caps := by
        intro hdA
        exact Finset.disjoint_left.mp A.disjoint_startSet_endSet
          (mem_startSet.mpr ⟨d, hdA, hdb.symm⟩) (mem_endSet.mpr ⟨c, hcA, rfl⟩)
      have hd_le := hmax d (Finset.mem_symmDiff.mpr (Or.inr ⟨hdB, hd_not_A⟩))
      linarith [c.lt]
    · have hdc' : d ≠ c' := fun heq => (ne_of_lt hlt) (hde ▸ congrArg Cap.e heq)
      have hdb_ne : d.b ≠ c'.b := fun heq => hdc' (B.b_injOn hdB hc'B heq)
      have hdb_gt : c'.b < d.b := by
        rcases lt_or_gt_of_ne hdb_ne with h1 | h2
        · exfalso
          exact B.noncrossing d hdB c' hc'B ⟨h1, hde ▸ (hc'b ▸ c.lt), hde ▸ hlt⟩
        · exact h2
      have hd_not_A : d ∉ A.caps := by
        intro hdA
        have hdc : d ≠ c := fun heq => (ne_of_gt hdb_gt) (hc'b ▸ congrArg Cap.b heq)
        exact Finset.disjoint_left.mp (A.disjoint_endpoints d hdA c hcA hdc)
          (Cap.mem_endpoints.mpr (Or.inr hde)) (Cap.mem_endpoints.mpr (Or.inr rfl))
      have hd_le := hmax d (Finset.mem_symmDiff.mpr (Or.inr ⟨hdB, hd_not_A⟩))
      linarith
  · obtain ⟨d, hdA, hd_eq⟩ := A.interior_covered c hcA c'.e (hc'b.symm ▸ c'.lt) hgt
    rcases hd_eq with hdb | hde
    · have hd_not_B : d ∉ B.caps := by
        intro hdB
        exact Finset.disjoint_left.mp B.disjoint_startSet_endSet
          (mem_startSet.mpr ⟨d, hdB, hdb.symm⟩) (mem_endSet.mpr ⟨c', hc'B, rfl⟩)
      have hd_le := hmax d (Finset.mem_symmDiff.mpr (Or.inl ⟨hdA, hd_not_B⟩))
      linarith [c'.lt]
    · have hdc : d ≠ c := fun heq => (ne_of_lt hgt) (hde ▸ congrArg Cap.e heq)
      have hdb_ne : d.b ≠ c.b := fun heq => hdc (A.b_injOn hdA hcA heq)
      have hdb_gt : c.b < d.b := by
        rcases lt_or_gt_of_ne hdb_ne with h1 | h2
        · exfalso
          exact A.noncrossing d hdA c hcA ⟨h1, hde ▸ (hc'b.symm ▸ c'.lt), hde ▸ hgt⟩
        · exact h2
      have hd_not_B : d ∉ B.caps := by
        intro hdB
        have hdc' : d ≠ c' := fun heq => (ne_of_gt hdb_gt) (hc'b.symm ▸ congrArg Cap.b heq)
        exact Finset.disjoint_left.mp (B.disjoint_endpoints d hdB c' hc'B hdc')
          (Cap.mem_endpoints.mpr (Or.inr hde)) (Cap.mem_endpoints.mpr (Or.inr rfl))
      have hd_le := hmax d (Finset.mem_symmDiff.mpr (Or.inl ⟨hdA, hd_not_B⟩))
      linarith

/-- Translate all caps in a diagram by `d : ℤ`. -/
def shift (d : ℤ) (D : CapDiagram) : CapDiagram where
  caps := D.caps.image (Cap.shift d)
  disjoint_endpoints := by
    intro c₁' hc₁' c₂' hc₂' hne
    rcases Finset.mem_image.mp hc₁' with ⟨c₁, hc₁, rfl⟩
    rcases Finset.mem_image.mp hc₂' with ⟨c₂, hc₂, rfl⟩
    have hcc : c₁ ≠ c₂ := fun h => hne (congrArg _ h)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Cap.mem_endpoints, Cap.shift_b, Cap.shift_e] at hx₁ hx₂
    have hdisj := Finset.disjoint_left.mp (D.disjoint_endpoints c₁ hc₁ c₂ hc₂ hcc)
    exact hdisj (a := x - d) (by simp only [Cap.mem_endpoints]; omega)
      (by simp only [Cap.mem_endpoints]; omega)
  noncrossing := by
    intro c₁' hc₁' c₂' hc₂' ⟨h1, h2, h3⟩
    rcases Finset.mem_image.mp hc₁' with ⟨c₁, hc₁, rfl⟩
    rcases Finset.mem_image.mp hc₂' with ⟨c₂, hc₂, rfl⟩
    simp only [Cap.shift_b, Cap.shift_e] at h1 h2 h3
    exact D.noncrossing c₁ hc₁ c₂ hc₂ ⟨by omega, by omega, by omega⟩
  interior_covered := by
    intro c' hc' x hbx hxe
    rcases Finset.mem_image.mp hc' with ⟨c, hc, rfl⟩
    simp only [Cap.shift_b, Cap.shift_e] at hbx hxe
    obtain ⟨c'', hc'', hcov⟩ := D.interior_covered c hc (x - d) (by omega) (by omega)
    refine ⟨c''.shift d, Finset.mem_image_of_mem _ hc'', ?_⟩
    simp only [Cap.shift_b, Cap.shift_e]
    omega

@[simp]
theorem mem_caps_shift {d : ℤ} {D : CapDiagram} {c : Cap} :
    c ∈ (D.shift d).caps ↔ ∃ c' ∈ D.caps, c'.shift d = c := by
  simp [shift]

@[simp]
theorem startSet_shift (d : ℤ) (D : CapDiagram) :
    (D.shift d).startSet = D.startSet.map ⟨(· + d), add_left_injective d⟩ := by
  ext x
  simp only [mem_startSet, mem_caps_shift, mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨c, ⟨c', hc', rfl⟩, rfl⟩
    exact ⟨c'.b, ⟨c', hc', rfl⟩, rfl⟩
  · rintro ⟨y, ⟨c', hc', rfl⟩, rfl⟩
    exact ⟨c'.shift d, ⟨c', hc', rfl⟩, rfl⟩

@[simp]
theorem endSet_shift (d : ℤ) (D : CapDiagram) :
    (D.shift d).endSet = D.endSet.map ⟨(· + d), add_left_injective d⟩ := by
  ext x
  simp only [mem_endSet, mem_caps_shift, mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨c, ⟨c', hc', rfl⟩, rfl⟩
    exact ⟨c'.e, ⟨c', hc', rfl⟩, rfl⟩
  · rintro ⟨y, ⟨c', hc', rfl⟩, rfl⟩
    exact ⟨c'.shift d, ⟨c', hc', rfl⟩, rfl⟩

@[simp]
theorem shift_shift (d₁ d₂ : ℤ) (D : CapDiagram) :
    (D.shift d₁).shift d₂ = D.shift (d₁ + d₂) := by
  apply ext_startSet
  simp only [startSet_shift, Finset.map_map]
  ext x
  simp only [Finset.mem_map, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, by omega⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, by omega⟩

/-- A cap diagram matches `D_{wt}(f)` if every cap connects a `·` to a `×` of `f`. -/
def Matches (D : CapDiagram) (f : WeightFn) : Prop :=
  ∀ c ∈ D.caps, f c.b ≠ f c.e

theorem matches_iff {D : CapDiagram} {f : WeightFn} :
    D.Matches f ↔ ∀ c ∈ D.caps, f c.b ≠ f c.e := Iff.rfl

theorem matches_shift_iff (d : ℤ) (D : CapDiagram) (f : WeightFn) :
    (D.shift d).Matches (f.shift d) ↔ D.Matches f := by
  simp only [Matches, mem_caps_shift, forall_exists_index, and_imp]
  constructor
  · intro h c hc
    have := h (c.shift d) c hc rfl
    simpa [Cap.shift_b, Cap.shift_e, WeightFn.shift_apply] using this
  · intro h c' c hc rfl
    simpa [Cap.shift_b, Cap.shift_e, WeightFn.shift_apply] using h c hc

end CapDiagram

/-! ### Greedy right-to-left cap diagram construction `D_{cap}(f)` -/

private theorem nextAvailable_nonempty (U : Finset ℤ) (a : ℤ) :
    (((Finset.range (U.card + 1)).image (fun k : ℕ => a + 1 + (k : ℤ))) \ U).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  have hsub : ((Finset.range (U.card + 1)).image (fun k : ℕ => a + 1 + (k : ℤ))) ⊆ U :=
    Finset.sdiff_eq_empty_iff_subset.mp hemp
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range] at hcard
  omega

/-- Find the smallest integer strictly greater than `a` not belonging to `U`. -/
private def nextAvailable (U : Finset ℤ) (a : ℤ) : ℤ :=
  (((Finset.range (U.card + 1)).image (fun k : ℕ => a + 1 + (k : ℤ))) \ U).min'
    (nextAvailable_nonempty U a)

private theorem nextAvailable_gt (U : Finset ℤ) (a : ℤ) : a < nextAvailable U a := by
  have hmem := Finset.min'_mem _ (nextAvailable_nonempty U a)
  simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_range] at hmem
  obtain ⟨⟨k, _, hk⟩, _⟩ := hmem
  dsimp only [nextAvailable]
  omega

private theorem nextAvailable_not_mem (U : Finset ℤ) (a : ℤ) : nextAvailable U a ∉ U := by
  have hmem := Finset.min'_mem _ (nextAvailable_nonempty U a)
  exact (Finset.mem_sdiff.mp hmem).2

private theorem mem_of_gt_lt_nextAvailable {U : Finset ℤ} {a x : ℤ}
    (hax : a < x) (hxe : x < nextAvailable U a) : x ∈ U := by
  by_contra hxU
  have hnonneg : 0 ≤ x - a - 1 := by omega
  have htoNat : ((x - a - 1).toNat : ℤ) = x - a - 1 := Int.toNat_of_nonneg hnonneg
  have hk_lt : (x - a - 1).toNat < U.card + 1 := by
    by_contra hge
    have hmem_big : a + 1 + (U.card : ℤ) ∈
        ((Finset.range (U.card + 1)).image (fun k : ℕ => a + 1 + (k : ℤ))) \ U := by
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_image.mpr ⟨U.card, Finset.mem_range.mpr (Nat.lt_succ_self _), rfl⟩, ?_⟩
      intro hU
      have hsub : ((Finset.range (U.card + 1)).image (fun k : ℕ => a + 1 + (k : ℤ))) ⊆ U := by
        intro z hz
        simp only [Finset.mem_image, Finset.mem_range] at hz
        obtain ⟨k, hk, rfl⟩ := hz
        by_cases hkeq : k = U.card
        · subst hkeq; exact hU
        · by_contra hzU
          have hle : nextAvailable U a ≤ a + 1 + (k : ℤ) :=
            Finset.min'_le _ _ (Finset.mem_sdiff.mpr
              ⟨Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩, hzU⟩)
          omega
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range] at hcard
      omega
    have hle : nextAvailable U a ≤ a + 1 + (U.card : ℤ) := Finset.min'_le _ _ hmem_big
    omega
  have hmem_x : x ∈ ((Finset.range (U.card + 1)).image (fun k : ℕ => a + 1 + (k : ℤ))) \ U := by
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_image.mpr ⟨(x - a - 1).toNat, Finset.mem_range.mpr hk_lt, by omega⟩, hxU⟩
  exact (not_le_of_gt hxe) (Finset.min'_le _ _ hmem_x)

/-- Recursive right-to-left greedy construction of caps for remaining starts `rem` with
unavailable integers `U`. -/
private def greedyCapsAux : ℕ → Finset ℤ → Finset ℤ → Finset Cap
  | 0, _, _ => ∅
  | n + 1, U, rem =>
    if h : rem.Nonempty then
      let a := rem.max' h
      let e := nextAvailable U a
      insert ⟨a, e, nextAvailable_gt U a⟩ (greedyCapsAux n (insert e U) (rem.erase a))
    else
      ∅

private structure GreedyInv (U rem : Finset ℤ) (caps : Finset Cap) : Prop where
  start_eq : caps.image Cap.b = rem
  cap_b_mem_U : ∀ c ∈ caps, c.b ∈ U
  cap_e_not_mem_U : ∀ c ∈ caps, c.e ∉ U
  disjoint_ep : ∀ c₁ ∈ caps, ∀ c₂ ∈ caps, c₁ ≠ c₂ → Disjoint c₁.endpoints c₂.endpoints
  noncross : ∀ c₁ ∈ caps, ∀ c₂ ∈ caps, ¬ (c₁.b < c₂.b ∧ c₂.b < c₁.e ∧ c₁.e < c₂.e)
  covered : ∀ c ∈ caps, ∀ x : ℤ, c.b < x → x < c.e → x ∈ U ∨ ∃ c' ∈ caps, x = c'.e

private theorem greedyCapsAux_inv (n : ℕ) (U rem : Finset ℤ)
    (hsub : rem ⊆ U) (hcard : rem.card ≤ n) :
    GreedyInv U rem (greedyCapsAux n U rem) := by
  induction n generalizing U rem with
  | zero =>
    have hemp : rem = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    subst hemp
    simp only [greedyCapsAux]
    exact ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
  | succ n ih =>
    simp only [greedyCapsAux]
    split_ifs with hne
    · set a := rem.max' hne
      set e := nextAvailable U a
      let c₀ : Cap := ⟨a, e, nextAvailable_gt U a⟩
      have ha_mem : a ∈ rem := Finset.max'_mem rem hne
      have ha_U : a ∈ U := hsub ha_mem
      have he_gt : a < e := nextAvailable_gt U a
      have he_not_U : e ∉ U := nextAvailable_not_mem U a
      have hsub' : rem.erase a ⊆ insert e U :=
        (Finset.erase_subset a rem).trans (hsub.trans (Finset.subset_insert e U))
      have hcard' : (rem.erase a).card ≤ n := by
        rw [Finset.card_erase_of_mem ha_mem]
        omega
      have inv' := ih (insert e U) (rem.erase a) hsub' hcard'
      have hc'_b_lt : ∀ c' ∈ greedyCapsAux n (insert e U) (rem.erase a), c'.b < a := by
        intro c' hc'
        have hmem_erase : c'.b ∈ rem.erase a := by
          rw [← inv'.start_eq]
          exact Finset.mem_image_of_mem _ hc'
        have hne_a : c'.b ≠ a := (Finset.mem_erase.mp hmem_erase).1
        have hle_a : c'.b ≤ a := Finset.le_max' rem c'.b (Finset.mem_of_mem_erase hmem_erase)
        omega
      have hc'_ep_not_ae : ∀ c' ∈ greedyCapsAux n (insert e U) (rem.erase a),
          Disjoint c₀.endpoints c'.endpoints := by
        intro c' hc'
        have hlt_a := hc'_b_lt c' hc'
        have hce_not : c'.e ∉ insert e U := inv'.cap_e_not_mem_U c' hc'
        have hce_ne_e : c'.e ≠ e := fun h => hce_not (h ▸ Finset.mem_insert_self e U)
        have hce_ne_a : c'.e ≠ a := fun h => hce_not (Finset.mem_insert_of_mem (h ▸ ha_U))
        rw [Finset.disjoint_left]
        intro x hx₀ hx'
        simp only [c₀, Cap.mem_endpoints] at hx₀ hx'
        omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Finset.image_insert, inv'.start_eq, Finset.insert_erase ha_mem]
      · intro c hc
        rcases Finset.mem_insert.mp hc with rfl | hc'
        · exact ha_U
        · have hb' : c.b ∈ rem.erase a := by
            rw [← inv'.start_eq]
            exact Finset.mem_image_of_mem _ hc'
          exact hsub (Finset.mem_of_mem_erase hb')
      · intro c hc
        rcases Finset.mem_insert.mp hc with rfl | hc'
        · exact he_not_U
        · intro hcU
          exact inv'.cap_e_not_mem_U c hc' (Finset.mem_insert_of_mem hcU)
      · intro c₁ hc₁ c₂ hc₂ hne_c
        rcases Finset.mem_insert.mp hc₁ with rfl | hc₁' <;>
          rcases Finset.mem_insert.mp hc₂ with rfl | hc₂'
        · exact absurd rfl hne_c
        · exact hc'_ep_not_ae c₂ hc₂'
        · exact (hc'_ep_not_ae c₁ hc₁').symm
        · exact inv'.disjoint_ep c₁ hc₁' c₂ hc₂' hne_c
      · intro c₁ hc₁ c₂ hc₂ ⟨h1, h2, h3⟩
        rcases Finset.mem_insert.mp hc₁ with rfl | hc₁' <;>
          rcases Finset.mem_insert.mp hc₂ with rfl | hc₂'
        · omega
        · have := hc'_b_lt c₂ hc₂'
          dsimp only [c₀] at h1
          omega
        · have hlt := hc'_b_lt c₁ hc₁'
          have hce_not := inv'.cap_e_not_mem_U c₁ hc₁'
          dsimp only [c₀] at h2 h3
          have hxU : c₁.e ∈ U := mem_of_gt_lt_nextAvailable h2 h3
          exact hce_not (Finset.mem_insert_of_mem hxU)
        · exact inv'.noncross c₁ hc₁' c₂ hc₂' ⟨h1, h2, h3⟩
      · intro c hc x hbx hxe
        rcases Finset.mem_insert.mp hc with rfl | hc'
        · exact Or.inl (mem_of_gt_lt_nextAvailable hbx hxe)
        · rcases inv'.covered c hc' x hbx hxe with hxU | ⟨c'', hc'', hxeq⟩
          · rcases Finset.mem_insert.mp hxU with rfl | hxU₀
            · exact Or.inr ⟨c₀, Finset.mem_insert_self _ _, rfl⟩
            · exact Or.inl hxU₀
          · exact Or.inr ⟨c'', Finset.mem_insert_of_mem hc'', hxeq⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩

/-- The cap diagram `D_{cap}(f)` constructed greedily from right to left from `f⁻¹(×)`. -/
noncomputable def capDiagramOfWeight (f : WeightFn) : CapDiagram :=
  let inv := greedyCapsAux_inv f.atypicality f.supp f.supp (Finset.Subset.refl _) le_rfl
  { caps := greedyCapsAux f.atypicality f.supp f.supp
    disjoint_endpoints := inv.disjoint_ep
    noncrossing := inv.noncross
    interior_covered := by
      intro c hc x hbx hxe
      rcases inv.covered c hc x hbx hxe with hxsupp | ⟨c', hc', rfl⟩
      · rw [← inv.start_eq, Finset.mem_image] at hxsupp
        obtain ⟨c', hc', rfl⟩ := hxsupp
        exact ⟨c', hc', Or.inl rfl⟩
      · exact ⟨c', hc', Or.inr rfl⟩ }

@[simp]
theorem startSet_capDiagramOfWeight (f : WeightFn) :
    (capDiagramOfWeight f).startSet = f.supp := by
  have inv := greedyCapsAux_inv f.atypicality f.supp f.supp (Finset.Subset.refl _) le_rfl
  exact inv.start_eq

@[simp]
theorem card_caps_capDiagramOfWeight (f : WeightFn) :
    (capDiagramOfWeight f).caps.card = f.atypicality := by
  rw [← CapDiagram.card_startSet, startSet_capDiagramOfWeight, WeightFn.atypicality]

theorem capDiagramOfWeight_injective : Function.Injective capDiagramOfWeight := by
  intro f g h
  have hs : f.supp = g.supp := by
    rw [← startSet_capDiagramOfWeight f, ← startSet_capDiagramOfWeight g, h]
  rw [← f.ofFinset_supp, ← g.ofFinset_supp, hs]

theorem capDiagramOfWeight_ofFinset_startSet (D : CapDiagram) :
    capDiagramOfWeight (WeightFn.ofFinset D.startSet) = D := by
  apply CapDiagram.ext_startSet
  simp

theorem capDiagramOfWeight_end_minimal {f : WeightFn} {c : Cap}
    (hc : c ∈ (capDiagramOfWeight f).caps) :
    (c.e ∉ f.supp ∧ ∀ c' ∈ (capDiagramOfWeight f).caps, c' ≠ c → c'.e ≠ c.e) ∧
      ∀ x : ℤ, c.b < x → x < c.e →
        x ∈ f.supp ∨ ∃ c' ∈ (capDiagramOfWeight f).caps, c.b < c'.b ∧ x = c'.e := by
  set D := capDiagramOfWeight f
  refine ⟨⟨?_, fun c' hc' hne heq => hne (D.e_injOn hc' hc heq)⟩, fun x hbx hxe => ?_⟩
  · rw [← startSet_capDiagramOfWeight f]
    intro hmem
    exact Finset.disjoint_left.mp D.disjoint_startSet_endSet hmem
      (CapDiagram.mem_endSet.mpr ⟨c, hc, rfl⟩)
  · obtain ⟨c', hc', hcov⟩ := D.interior_covered c hc x hbx hxe
    rcases hcov with rfl | rfl
    · exact Or.inl (startSet_capDiagramOfWeight f ▸ CapDiagram.mem_startSet.mpr ⟨c', hc', rfl⟩)
    · have hne : c' ≠ c := fun h => (ne_of_lt hxe) (congrArg Cap.e h)
      have hcb_ne : c'.b ≠ c.b := fun h => hne (D.b_injOn hc' hc h)
      rcases lt_or_gt_of_ne hcb_ne with hlt | hgt
      · exfalso
        exact D.noncrossing c' hc' c hc ⟨hlt, hbx, hxe⟩
      · exact Or.inr ⟨c', hc', hgt, rfl⟩

/-- Bijection between rank-`r` weight functions `F_r` and cap diagrams with `r` caps. -/
noncomputable def weightOfRankEquivCapDiagram (r : ℕ) :
    WeightFn.OfRank r ≃ {D : CapDiagram // D.caps.card = r} where
  toFun g := ⟨capDiagramOfWeight g.1, by rw [card_caps_capDiagramOfWeight, g.2]⟩
  invFun D := ⟨WeightFn.ofFinset D.1.startSet, by simp [D.2]⟩
  left_inv g := by
    ext x
    change decide (x ∈ (capDiagramOfWeight g.1).startSet) = g.1 x
    rw [Bool.eq_iff_iff, decide_eq_true_iff, startSet_capDiagramOfWeight, WeightFn.mem_supp]
  right_inv D := by
    ext1
    exact capDiagramOfWeight_ofFinset_startSet D.1

@[simp]
theorem capDiagramOfWeight_shift (c : ℤ) (f : WeightFn) :
    capDiagramOfWeight (f.shift c) = (capDiagramOfWeight f).shift c := by
  apply CapDiagram.ext_startSet
  rw [startSet_capDiagramOfWeight, WeightFn.supp_shift, CapDiagram.startSet_shift,
    startSet_capDiagramOfWeight]

/-! ### The matching set `♭ f` -/

theorem supp_subset_Icc_of_matches {f : WeightFn} (hr : 0 < f.atypicality)
    {g : WeightFn} (hg_rank : g.atypicality = f.atypicality)
    (hmatch : (capDiagramOfWeight g).Matches f) :
    g.supp ⊆ Finset.Icc (f.minCross hr - f.atypicality) (f.maxCross hr) := by
  intro b hb
  rw [← startSet_capDiagramOfWeight g, CapDiagram.mem_startSet] at hb
  obtain ⟨c, hc, rfl⟩ := hb
  have hm := hmatch c hc
  rw [Finset.mem_Icc]
  have hle_max : c.b ≤ f.maxCross hr := by
    by_contra! hgt
    have hce_gt : f.maxCross hr < c.e := lt_trans hgt c.lt
    have hfb : f c.b = false := by
      by_contra hfb'
      have htb : f c.b = true := Bool.eq_true_of_not_eq_false hfb'
      have := WeightFn.le_maxCross_of_mem_supp hr (WeightFn.mem_supp.mpr htb)
      omega
    have hfe : f c.e = false := by
      by_contra hfe'
      have hte : f c.e = true := Bool.eq_true_of_not_eq_false hfe'
      have := WeightFn.le_maxCross_of_mem_supp hr (WeightFn.mem_supp.mpr hte)
      omega
    exact hm (hfb.trans hfe.symm)
  refine ⟨?_, hle_max⟩
  by_cases hlt_min : c.b < f.minCross hr
  · have hfb : f c.b = false := by
      by_contra hfb'
      have htb : f c.b = true := Bool.eq_true_of_not_eq_false hfb'
      have := WeightFn.minCross_le_of_mem_supp hr (WeightFn.mem_supp.mpr htb)
      omega
    have hfe : f c.e = true := by
      rcases Bool.dichotomy (f c.e) with h | h
      · exact absurd (hfb.trans h.symm) hm
      · exact h
    have hmin_le_e : f.minCross hr ≤ c.e :=
      WeightFn.minCross_le_of_mem_supp hr (WeightFn.mem_supp.mpr hfe)
    have hsub_ioo : Finset.Ioo c.b (f.minCross hr) ⊆ g.supp.erase c.b := by
      intro x hx
      rw [Finset.mem_Ioo] at hx
      rw [Finset.mem_erase, ← startSet_capDiagramOfWeight g, CapDiagram.mem_startSet]
      refine ⟨by omega, ?_⟩
      obtain ⟨c', hc', hcov⟩ := (capDiagramOfWeight g).interior_covered c hc x hx.1 (by omega)
      rcases hcov with rfl | rfl
      · exact ⟨c', hc', rfl⟩
      · exfalso
        have hc'b_lt : c'.b < f.minCross hr := lt_trans c'.lt hx.2
        have hfc'b : f c'.b = false := by
          by_contra h1
          have := WeightFn.minCross_le_of_mem_supp hr
            (WeightFn.mem_supp.mpr (Bool.eq_true_of_not_eq_false h1))
          omega
        have hfc'e : f c'.e = false := by
          by_contra h1
          have := WeightFn.minCross_le_of_mem_supp hr
            (WeightFn.mem_supp.mpr (Bool.eq_true_of_not_eq_false h1))
          omega
        exact hmatch c' hc' (hfc'b.trans hfc'e.symm)
    have hcard_ioo := Finset.card_le_card hsub_ioo
    rw [Finset.card_erase_of_mem (startSet_capDiagramOfWeight g ▸
        CapDiagram.mem_startSet.mpr ⟨c, hc, rfl⟩)] at hcard_ioo
    have hcard_g : g.supp.card = f.atypicality := hg_rank
    have hcard_int : (Finset.Ioo c.b (f.minCross hr)).card = (f.minCross hr - c.b - 1).toNat := by
      rw [Int.card_Ioo]
    omega
  · omega

/-- The finite set `♭ f` of rank-`r` weights `g ∈ F_r` whose cap diagram `D_{cap}(g)` matches
`D_{wt}(f)`. -/
noncomputable def matchingSet (f : WeightFn) : Finset (WeightFn.OfRank f.atypicality) := by
  classical
  exact if hr : 0 < f.atypicality then
    let box := Finset.Icc (f.minCross hr - f.atypicality) (f.maxCross hr)
    ((box.powersetCard f.atypicality).attach.map
      ⟨fun s => ⟨WeightFn.ofFinset s.1,
          (WeightFn.atypicality_ofFinset s.1).trans (Finset.mem_powersetCard.mp s.2).2⟩,
       fun s₁ s₂ h => by
         ext x
         have h' := congrArg (fun (g : WeightFn.OfRank f.atypicality) => g.1 x = true) h
         change (decide (x ∈ s₁.1) = true) = (decide (x ∈ s₂.1) = true) at h'
         simpa [decide_eq_true_eq] using h'⟩).filter
      (fun g => (capDiagramOfWeight g.1).Matches f)
  else
    {⟨WeightFn.ofFinset ∅, by simp [Nat.eq_zero_of_not_pos hr]⟩}

@[simp]
theorem mem_matchingSet {f : WeightFn} {g : WeightFn.OfRank f.atypicality} :
    g ∈ matchingSet f ↔ (capDiagramOfWeight g.1).Matches f := by
  classical
  by_cases hr : 0 < f.atypicality
  · simp only [matchingSet, hr, ↓reduceDIte, Finset.mem_filter, Finset.mem_map,
      Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨⟨s, _, rfl⟩, hm⟩
      exact hm
    · intro hm
      refine ⟨⟨g.1.supp, Finset.mem_powersetCard.mpr
        ⟨supp_subset_Icc_of_matches hr g.2 hm, g.2⟩, ?_⟩, hm⟩
      ext x
      change decide (x ∈ g.1.supp) = g.1 x
      rw [Bool.eq_iff_iff, decide_eq_true_iff, WeightFn.mem_supp]
  · have hr0 : f.atypicality = 0 := Nat.eq_zero_of_not_pos hr
    simp only [matchingSet, hr, ↓reduceDIte, Finset.mem_singleton]
    constructor
    · rintro rfl
      intro c hc
      have hcard : (capDiagramOfWeight (WeightFn.ofFinset ∅)).caps.card = 0 := by simp
      rw [Finset.card_eq_zero.mp hcard] at hc
      simp at hc
    · intro _
      ext x
      have hemp : g.1.supp = ∅ := Finset.card_eq_zero.mp (g.2.trans hr0)
      have hnot : x ∉ g.1.supp := hemp ▸ Finset.notMem_empty x
      change g.1 x = WeightFn.ofFinset ∅ x
      simp only [WeightFn.ofFinset_apply, Finset.notMem_empty, decide_false]
      exact Bool.eq_false_iff.mpr (mt WeightFn.mem_supp.mpr hnot)

theorem self_mem_matchingSet (f : WeightFn) :
    (⟨f, rfl⟩ : WeightFn.OfRank f.atypicality) ∈ matchingSet f := by
  rw [mem_matchingSet]
  intro c hc
  have hcb : c.b ∈ f.supp :=
    startSet_capDiagramOfWeight f ▸ CapDiagram.mem_startSet.mpr ⟨c, hc, rfl⟩
  have hce : c.e ∉ f.supp := (capDiagramOfWeight_end_minimal hc).1.1
  rw [WeightFn.mem_supp] at hcb hce
  rw [hcb]
  have hfe : f c.e = false := Bool.eq_false_iff.mpr hce
  rw [hfe]
  decide

theorem mem_supp_le_maxCross_of_mem_matchingSet {f : WeightFn} (hr : 0 < f.atypicality)
    {g : WeightFn.OfRank f.atypicality} (hg : g ∈ matchingSet f) {x : ℤ} (hx : x ∈ g.1.supp) :
    x ≤ f.maxCross hr :=
  (Finset.mem_Icc.mp (supp_subset_Icc_of_matches hr g.2 (mem_matchingSet.mp hg) hx)).2

/-- Translation by `c` maps `♭ f` bijectively onto `♭ (f.shift c)`. -/
noncomputable def matchingSetShiftEquiv (c : ℤ) (f : WeightFn) :
    {g // g ∈ matchingSet f} ≃ {g // g ∈ matchingSet (f.shift c)} where
  toFun g :=
    ⟨⟨g.1.1.shift c, by rw [WeightFn.atypicality_shift, g.1.2, WeightFn.atypicality_shift]⟩,
      by
        rw [mem_matchingSet, capDiagramOfWeight_shift, CapDiagram.matches_shift_iff]
        exact mem_matchingSet.mp g.2⟩
  invFun g :=
    ⟨⟨g.1.1.shift (-c),
      (WeightFn.atypicality_shift (-c) g.1.1).trans
        (g.1.2.trans (WeightFn.atypicality_shift c f))⟩,
    by
      rw [mem_matchingSet, capDiagramOfWeight_shift]
      have hg := mem_matchingSet.mp g.2
      rw [← CapDiagram.matches_shift_iff (-c), WeightFn.shift_shift, add_neg_cancel,
        WeightFn.shift_zero] at hg
      exact hg⟩
  left_inv g := by
    ext x
    simp
  right_inv g := by
    ext x
    simp

theorem card_matchingSet_shift (c : ℤ) (f : WeightFn) :
    (matchingSet (f.shift c)).card = (matchingSet f).card := by
  simpa using Fintype.card_congr (matchingSetShiftEquiv c f).symm

theorem card_matchingSet_eq_of_shiftEq {f g : WeightFn} (h : WeightFn.ShiftEq f g) :
    (matchingSet f).card = (matchingSet g).card := by
  obtain ⟨c, rfl⟩ := h
  exact (card_matchingSet_shift c f).symm

/-! ### Catalan recurrence and bounded Catalan diagrams (`Eq. 1.4` and `Remark 1.2`) -/

/-- Equation `(1.4)`: the 1-indexed Fundamental Recurrence for Catalan numbers,
`C_{r+1} = ∑_{i=1}^{r+1} C_{r-i+1} C_{i-1}`. -/
theorem catalan_succ_one_indexed (r : ℕ) :
    catalan (r + 1) = ∑ i ∈ Finset.Icc 1 (r + 1), catalan (r + 1 - i) * catalan (i - 1) := by
  rw [catalan_succ, Finset.sum_fin_eq_sum_range]
  symm
  refine Finset.sum_bij (fun i _ => r + 1 - i) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    rw [Finset.mem_range]
    omega
  · intro i₁ hi₁ i₂ hi₂ h
    simp only [Finset.mem_Icc] at hi₁ hi₂
    omega
  · intro k hk
    rw [Finset.mem_range] at hk
    refine ⟨r + 1 - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    have hlt : r + 1 - i < r + 1 := by omega
    simp only [hlt, ↓reduceDIte]
    congr 2
    omega

private def planarEmbedFin {n : ℕ} (hn : 1 ≤ n) (i : Fin (2 * (n - 1))) : Fin (2 * n) :=
  ⟨i.1 + 1, by have := i.isLt; omega⟩

private theorem planarEmbedFin_val {n : ℕ} (hn : 1 ≤ n) (i : Fin (2 * (n - 1))) :
    (planarEmbedFin hn i : ℕ) = i.1 + 1 := rfl

private theorem planarToSmall_bounds {n : ℕ} (hn : 1 ≤ n)
    (x : {x : TauCeti.PlanarMatching (2 * n) //
      x.1.val ⟨0, by omega⟩ = ⟨2 * n - 1, by omega⟩})
    (i : Fin (2 * (n - 1))) :
    1 ≤ (x.1.1.val (planarEmbedFin hn i) : ℕ) ∧
      (x.1.1.val (planarEmbedFin hn i) : ℕ) ≤ 2 * (n - 1) := by
  have hi := i.isLt
  have h0 : x.1.1.val ⟨0, by omega⟩ = ⟨2 * n - 1, by omega⟩ := x.2
  have hlast : x.1.1.val ⟨2 * n - 1, by omega⟩ = ⟨0, by omega⟩ := by
    have := congrArg x.1.1.val h0
    rw [x.1.1.apply_apply] at this
    exact this.symm
  have hne0 : (x.1.1.val (planarEmbedFin hn i) : ℕ) ≠ 0 := by
    intro hval
    have heq : x.1.1.val (planarEmbedFin hn i) = ⟨0, by omega⟩ := Fin.ext hval
    have heq' := congrArg x.1.1.val heq
    rw [x.1.1.apply_apply, h0] at heq'
    have hcon := congrArg Fin.val heq'
    rw [planarEmbedFin_val] at hcon
    dsimp at hcon
    omega
  have hnelast : (x.1.1.val (planarEmbedFin hn i) : ℕ) ≠ 2 * n - 1 := by
    intro hval
    have heq : x.1.1.val (planarEmbedFin hn i) = ⟨2 * n - 1, by omega⟩ := Fin.ext hval
    have heq' := congrArg x.1.1.val heq
    rw [x.1.1.apply_apply, hlast] at heq'
    have hcon := congrArg Fin.val heq'
    rw [planarEmbedFin_val] at hcon
    dsimp at hcon
    omega
  have hlt := (x.1.1.val (planarEmbedFin hn i)).isLt
  omega

private def planarToSmallFun {n : ℕ} (hn : 1 ≤ n)
    (x : {x : TauCeti.PlanarMatching (2 * n) //
      x.1.val ⟨0, by omega⟩ = ⟨2 * n - 1, by omega⟩})
    (i : Fin (2 * (n - 1))) : Fin (2 * (n - 1)) :=
  ⟨(x.1.1.val (planarEmbedFin hn i) : ℕ) - 1, by
    have hb := planarToSmall_bounds hn x i
    omega⟩

private theorem planarToSmallFun_val {n : ℕ} (hn : 1 ≤ n)
    (x : {x : TauCeti.PlanarMatching (2 * n) //
      x.1.val ⟨0, by omega⟩ = ⟨2 * n - 1, by omega⟩})
    (i : Fin (2 * (n - 1))) :
    (planarToSmallFun hn x i : ℕ) = (x.1.1.val (planarEmbedFin hn i) : ℕ) - 1 := by rfl

private theorem planarEmbedFin_toSmall {n : ℕ} (hn : 1 ≤ n)
    (x : {x : TauCeti.PlanarMatching (2 * n) //
      x.1.val ⟨0, by omega⟩ = ⟨2 * n - 1, by omega⟩})
    (i : Fin (2 * (n - 1))) :
    planarEmbedFin hn (planarToSmallFun hn x i) = x.1.1.val (planarEmbedFin hn i) := by
  have hb := (planarToSmall_bounds hn x i).1
  ext
  rw [planarEmbedFin_val, planarToSmallFun_val]
  omega

private def planarToSmall {n : ℕ} (hn : 1 ≤ n)
    (x : {x : TauCeti.PlanarMatching (2 * n) //
      x.1.val ⟨0, by omega⟩ = ⟨2 * n - 1, by omega⟩}) :
    TauCeti.PlanarMatching (2 * (n - 1)) :=
  have hinv : ∀ i, planarToSmallFun hn x (planarToSmallFun hn x i) = i := by
    intro i
    have hb := (planarToSmall_bounds hn x i).1
    ext
    rw [planarToSmallFun_val, planarEmbedFin_toSmall, x.1.1.apply_apply, planarEmbedFin_val]
    omega
  have hne : ∀ i, planarToSmallFun hn x i ≠ i := by
    intro i heq
    have hb := (planarToSmall_bounds hn x i).1
    have hval := congrArg Fin.val heq
    rw [planarToSmallFun_val] at hval
    have hfix : x.1.1.val (planarEmbedFin hn i) = planarEmbedFin hn i := by
      ext
      rw [planarEmbedFin_val]
      omega
    exact x.1.1.apply_ne (planarEmbedFin hn i) hfix
  let pm : TauCeti.PerfectMatching (Fin (2 * (n - 1))) :=
    TauCeti.PerfectMatching.mk ⟨planarToSmallFun hn x, planarToSmallFun hn x, hinv, hinv⟩ hinv hne
  ⟨pm, by
    rw [Equiv.Perm.isNoncrossingMatching_iff]
    intro a b hab hba hbc
    have ha1 := (planarToSmall_bounds hn x a).1
    have hb1 := (planarToSmall_bounds hn x b).1
    have hnc := Equiv.Perm.isNoncrossingMatching_iff.mp x.1.2
    simp only [pm, TauCeti.PerfectMatching.val_mk, Equiv.coe_fn_mk, Fin.lt_def,
      planarToSmallFun_val] at hab hba hbc
    refine hnc (a := planarEmbedFin hn a) (b := planarEmbedFin hn b) ?_ ?_ ?_ <;>
      (rw [Fin.lt_def]; (try simp only [planarEmbedFin_val]); omega)⟩

private theorem planarToSmall_val {n : ℕ} (hn : 1 ≤ n)
    (x : {x : TauCeti.PlanarMatching (2 * n) //
      x.1.val ⟨0, by omega⟩ = ⟨2 * n - 1, by omega⟩})
    (i : Fin (2 * (n - 1))) :
    (planarToSmall hn x).1.val i = planarToSmallFun hn x i := by
  dsimp only [planarToSmall]
  rw [TauCeti.PerfectMatching.val_mk]
  rfl

private def planarToBigFun {n : ℕ} (hn : 1 ≤ n) (y : TauCeti.PlanarMatching (2 * (n - 1)))
    (i : Fin (2 * n)) : Fin (2 * n) :=
  if h0 : i.1 = 0 then ⟨2 * n - 1, by omega⟩
  else if hlast : i.1 = 2 * n - 1 then ⟨0, by omega⟩
  else ⟨(y.1.val ⟨i.1 - 1, by have := i.isLt; omega⟩ : ℕ) + 1, by
    have := (y.1.val ⟨i.1 - 1, by have := i.isLt; omega⟩).isLt
    omega⟩

private theorem planarToBigFun_zero {n : ℕ} (hn : 1 ≤ n)
    (y : TauCeti.PlanarMatching (2 * (n - 1))) :
    planarToBigFun hn y ⟨0, by omega⟩ = ⟨2 * n - 1, by omega⟩ := by
  simp [planarToBigFun]

private theorem planarToBigFun_last {n : ℕ} (hn : 1 ≤ n)
    (y : TauCeti.PlanarMatching (2 * (n - 1))) :
    planarToBigFun hn y ⟨2 * n - 1, by omega⟩ = ⟨0, by omega⟩ := by
  have hne : 2 * n - 1 ≠ 0 := by omega
  simp [planarToBigFun, hne]

private theorem planarToBigFun_embed {n : ℕ} (hn : 1 ≤ n)
    (y : TauCeti.PlanarMatching (2 * (n - 1))) (j : Fin (2 * (n - 1))) :
    planarToBigFun hn y (planarEmbedFin hn j) = planarEmbedFin hn (y.1.val j) := by
  have hj := j.isLt
  have hne0 : (planarEmbedFin hn j).1 ≠ 0 := by rw [planarEmbedFin_val]; omega
  have hnelast : (planarEmbedFin hn j).1 ≠ 2 * n - 1 := by rw [planarEmbedFin_val]; omega
  simp only [planarToBigFun, hne0, ↓reduceDIte, hnelast]
  ext
  have hsub : (⟨(planarEmbedFin hn j).1 - 1, by
      have := (planarEmbedFin hn j).isLt; omega⟩ : Fin (2 * (n - 1))) = j := by
    ext
    rw [Fin.val_mk, planarEmbedFin_val]
    omega
  rw [Fin.val_mk, hsub, planarEmbedFin_val]

private def planarToBig {n : ℕ} (hn : 1 ≤ n) (y : TauCeti.PlanarMatching (2 * (n - 1))) :
    {x : TauCeti.PlanarMatching (2 * n) //
      x.1.val ⟨0, by omega⟩ = ⟨2 * n - 1, by omega⟩} :=
  have hinv : ∀ i, planarToBigFun hn y (planarToBigFun hn y i) = i := by
    intro i
    have hi := i.isLt
    by_cases h0 : i.1 = 0
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
      rw [hi0, planarToBigFun_zero, planarToBigFun_last]
    · by_cases hlast : i.1 = 2 * n - 1
      · have hilast : i = ⟨2 * n - 1, by omega⟩ := Fin.ext hlast
        rw [hilast, planarToBigFun_last, planarToBigFun_zero]
      · let j : Fin (2 * (n - 1)) := ⟨i.1 - 1, by omega⟩
        have hij : i = planarEmbedFin hn j := by
          ext; rw [planarEmbedFin_val]; dsimp [j]; omega
        rw [hij, planarToBigFun_embed, planarToBigFun_embed, y.1.apply_apply]
  have hne : ∀ i, planarToBigFun hn y i ≠ i := by
    intro i heq
    have hi := i.isLt
    by_cases h0 : i.1 = 0
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
      rw [hi0, planarToBigFun_zero] at heq
      have hcon := congrArg Fin.val heq
      dsimp at hcon
      omega
    · by_cases hlast : i.1 = 2 * n - 1
      · have hilast : i = ⟨2 * n - 1, by omega⟩ := Fin.ext hlast
        rw [hilast, planarToBigFun_last] at heq
        have hcon := congrArg Fin.val heq
        dsimp at hcon
        omega
      · let j : Fin (2 * (n - 1)) := ⟨i.1 - 1, by omega⟩
        have hij : i = planarEmbedFin hn j := by
          ext; rw [planarEmbedFin_val]; dsimp [j]; omega
        rw [hij, planarToBigFun_embed] at heq
        have hcon := congrArg Fin.val heq
        rw [planarEmbedFin_val, planarEmbedFin_val] at hcon
        have hfix : y.1.val j = j := Fin.ext (by omega)
        exact y.1.apply_ne j hfix
  let pm : TauCeti.PerfectMatching (Fin (2 * n)) :=
    TauCeti.PerfectMatching.mk ⟨planarToBigFun hn y, planarToBigFun hn y, hinv, hinv⟩ hinv hne
  ⟨⟨pm, by
    rw [Equiv.Perm.isNoncrossingMatching_iff]
    intro a b hab hba hbc
    have ha := a.isLt
    have hb := b.isLt
    simp only [pm, TauCeti.PerfectMatching.val_mk, Equiv.coe_fn_mk] at hba hbc
    by_cases ha0 : a.1 = 0
    · have ha0' : a = ⟨0, by omega⟩ := Fin.ext ha0
      rw [ha0', planarToBigFun_zero] at hbc
      have hlt := Fin.lt_def.mp hbc
      have hblt := (planarToBigFun hn y b).isLt
      dsimp at hlt
      omega
    · by_cases halast : a.1 = 2 * n - 1
      · exact absurd (Fin.lt_def.mp hab) (by omega)
      · by_cases hb0 : b.1 = 0
        · exact absurd (Fin.lt_def.mp hab) (by omega)
        · by_cases hblast : b.1 = 2 * n - 1
          · have hb' : b = ⟨2 * n - 1, by omega⟩ := Fin.ext hblast
            rw [hb', planarToBigFun_last] at hbc
            have hlt := Fin.lt_def.mp hbc
            dsimp at hlt
            omega
          · let a' : Fin (2 * (n - 1)) := ⟨a.1 - 1, by omega⟩
            let b' : Fin (2 * (n - 1)) := ⟨b.1 - 1, by omega⟩
            have haeq : a = planarEmbedFin hn a' := by
              ext; rw [planarEmbedFin_val]; dsimp [a']; omega
            have hbeq : b = planarEmbedFin hn b' := by
              ext; rw [planarEmbedFin_val]; dsimp [b']; omega
            rw [haeq, hbeq] at hab hba hbc
            rw [planarToBigFun_embed] at hba hbc
            rw [planarToBigFun_embed] at hbc
            have hy := Equiv.Perm.isNoncrossingMatching_iff.mp y.2
            simp only [Fin.lt_def, planarEmbedFin_val] at hab hba hbc
            exact hy (a := a') (b := b')
              (Fin.lt_def.mpr (by omega))
              (Fin.lt_def.mpr (by omega))
              (Fin.lt_def.mpr (by omega))⟩,
   by simp [pm, TauCeti.PerfectMatching.val_mk, planarToBigFun_zero]⟩

private theorem planarToBig_val {n : ℕ} (hn : 1 ≤ n)
    (y : TauCeti.PlanarMatching (2 * (n - 1))) (i : Fin (2 * n)) :
    (planarToBig hn y).1.1.val i = planarToBigFun hn y i := by
  dsimp only [planarToBig]
  rw [TauCeti.PerfectMatching.val_mk]
  rfl

/-- `Remark 1.2`: planar matchings on `2 * n` points (`n ≥ 1`) in which the leftmost
point `0` is joined to the rightmost point `2 * n - 1` correspond bijectively to unrestricted
planar matchings on `2 * (n - 1)` points. -/
def boundedPlanarMatchingEquiv (n : ℕ) (hn : 1 ≤ n) :
    {x : TauCeti.PlanarMatching (2 * n) //
      x.1.val ⟨0, by omega⟩ = ⟨2 * n - 1, by omega⟩} ≃
      TauCeti.PlanarMatching (2 * (n - 1)) where
  toFun := planarToSmall hn
  invFun := planarToBig hn
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    refine TauCeti.PerfectMatching.ext_of_eqOn (s := Set.univ)
      (fun _ h => absurd (Set.mem_univ _) h) fun i _ => ?_
    ext
    have hi := i.isLt
    rw [planarToBig_val]
    by_cases h0 : i.1 = 0
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
      rw [hi0, planarToBigFun_zero, x.2]
    · by_cases hlast : i.1 = 2 * n - 1
      · have hilast : i = ⟨2 * n - 1, by omega⟩ := Fin.ext hlast
        have h0' := congrArg x.1.1.val x.2
        rw [x.1.1.apply_apply] at h0'
        rw [hilast, planarToBigFun_last, ← h0']
      · let j : Fin (2 * (n - 1)) := ⟨i.1 - 1, by omega⟩
        have hij : i = planarEmbedFin hn j := by
          ext; rw [planarEmbedFin_val]; dsimp [j]; omega
        rw [hij, planarToBigFun_embed, planarEmbedFin_val, planarToSmall_val,
          planarToSmallFun_val]
        have hb := (planarToSmall_bounds hn x j).1
        omega
  right_inv y := by
    apply Subtype.ext
    refine TauCeti.PerfectMatching.ext_of_eqOn (s := Set.univ)
      (fun _ h => absurd (Set.mem_univ _) h) fun i _ => ?_
    ext
    rw [planarToSmall_val, planarToSmallFun_val, planarToBig_val, planarToBigFun_embed,
      planarEmbedFin_val]
    omega

/-- `Remark 1.2`: the number of noncrossing cap diagrams on `2 * n` points (`n ≥ 1`)
whose outermost cap joins the leftmost point to the rightmost point equals `C_{n-1}`. -/
theorem card_boundedPlanarMatching (n : ℕ) (hn : 1 ≤ n) :
    Fintype.card {x : TauCeti.PlanarMatching (2 * n) //
      x.1.val ⟨0, by omega⟩ = ⟨2 * n - 1, by omega⟩} = catalan (n - 1) := by
  rw [Fintype.card_congr (boundedPlanarMatchingEquiv n hn), ← Nat.card_eq_fintype_card,
    TauCeti.PlanarMatching.card_planarMatching]

end Papers.arxiv_2509_10868
