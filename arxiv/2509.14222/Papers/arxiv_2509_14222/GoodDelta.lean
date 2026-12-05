module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juvenal Murwanashyaka,
   "Friedman's $\mathsf{WD}$ is not parameter-free sequential", arXiv:2509.14222,
   https://arxiv.org/abs/2509.14222. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14222.ForcingPoset

import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Logic.Encodable.Basic

/-!
# Closure `\Delta`, Good Conditions, and Extension Closure (`ZerothLemmaGood`, `FirstLemmaGood`)

This module formalizes the closure operator $\Delta(\sigma; \vec{x})$ (`Delta`, `DeltaList`), the
goodness predicates $\mathsf{Good}_1(\sigma)$ (`Good1`) and $\mathsf{Good}_2(\sigma)$ (`Good2`)
with respect to the partial membership relation $\in^\sigma$ (`sigmaMem`), the existence of
$\mathsf{Good}_1$-closed extensions (`zerothLemmaGood`), upward persistence along $\subseteq$
(`firstLemmaGood`), and compiling counterexamples witnessing three proof-step slips in the
informal proof of `ZerothLemmaGood`.

## Main declarations

- `Papers.arxiv_2509_14222.DeltaMem`, `Delta`, `DeltaList`: smallest subset containing a seed
  set and closed under differences $\sigma(u) \setminus \sigma(v)$ and finite edits
  $(\sigma(u) \setminus A) \cup B$ within `dom(σ)`.
- `Papers.arxiv_2509_14222.Good1`, `sigmaMem`, `Good2`: finite-closure goodness and partial
  isomorphism goodness.
- `Papers.arxiv_2509_14222.zerothLemmaGood`: every `σ : ForcingCond` and `y : VStar` admit
  an extension `τ ≤ σ` with `y ∈ τ.dom` on which every finite sequence in `τ.dom` is `Good1 τ`.
- `Papers.arxiv_2509_14222.firstLemmaGood_good1`, `firstLemmaGood_good2`: persistence of
  `Good1` and `Good2` under extension `τ ≤ σ`.
- `Papers.arxiv_2509_14222.errata_zerothLemmaGood_y_not_in_dom_union_CD`,
  `Papers.arxiv_2509_14222.errata_zerothLemmaGood_inter_without_dom`,
  `Papers.arxiv_2509_14222.errata_zerothLemmaGood_empty_dom`: compiling counterexamples on
  `ForcingCond` to three inductive/edge-case claims in the informal proof of `ZerothLemmaGood`.
-/

@[expose] public section

namespace Papers.arxiv_2509_14222

section DeltaClosure

/-- Inductive membership predicate generating `\Delta(σ; S)`: the smallest subset of `VStar`
containing `S`, closed under `σ(u) \ σ(v)` for `u, v ∈ W ∩ dom(σ)`, and containing any
`v ∈ dom(σ)` with `σ(v) = (σ(u) \ A) ∪ B` for `u ∈ W` and finite `A, B ⊆ W`. -/
inductive DeltaMem (σ : ForcingCond) (S : Set VStar) : VStar → Prop
  | base {x : VStar} : x ∈ S → DeltaMem σ S x
  | diff {u v x : VStar} {Xu Xv : XFamily} :
      DeltaMem σ S u → DeltaMem σ S v →
      σ.toFun u = some Xu → σ.toFun v = some Xv →
      x ∈ (Xu : Set VStar) \ (Xv : Set VStar) → DeltaMem σ S x
  | mod {u v : VStar} {Xu Xv : XFamily} (A B : Finset VStar) :
      DeltaMem σ S u →
      σ.toFun u = some Xu → σ.toFun v = some Xv →
      (∀ a ∈ A, DeltaMem σ S a) → (∀ b ∈ B, DeltaMem σ S b) →
      (Xv : Set VStar) = ((Xu : Set VStar) \ (A : Set VStar)) ∪ (B : Set VStar) →
      DeltaMem σ S v

/-- Closure `\Delta(σ; S)` of a seed set `S ⊆ VStar` under `σ`. -/
def Delta (σ : ForcingCond) (S : Set VStar) : Set VStar :=
  {x | DeltaMem σ S x}

/-- Closure `\Delta(σ; xs)` of a finite list `xs : List VStar` under `σ`. -/
def DeltaList (σ : ForcingCond) (xs : List VStar) : Set VStar :=
  Delta σ {x | x ∈ xs}

@[simp, grind =]
theorem mem_delta_iff {σ : ForcingCond} {S : Set VStar} {x : VStar} :
    x ∈ Delta σ S ↔ DeltaMem σ S x :=
  Iff.rfl

@[simp, grind =]
theorem mem_deltaList_iff {σ : ForcingCond} {xs : List VStar} {x : VStar} :
    x ∈ DeltaList σ xs ↔ DeltaMem σ {y | y ∈ xs} x :=
  Iff.rfl

/-- Seed elements belong to `Delta σ S`. -/
theorem subset_delta (σ : ForcingCond) (S : Set VStar) : S ⊆ Delta σ S :=
  fun _ hx ↦ DeltaMem.base hx

/-- List elements belong to `DeltaList σ xs`. -/
theorem mem_deltaList_of_mem {σ : ForcingCond} {xs : List VStar} {x : VStar} (hx : x ∈ xs) :
    x ∈ DeltaList σ xs :=
  DeltaMem.base hx

/-- `Delta σ S` is closed under set differences `σ(u) \ σ(v)` for `u, v ∈ Delta σ S ∩ σ.dom`. -/
theorem mem_delta_of_diff {σ : ForcingCond} {S : Set VStar} {u v x : VStar} {Xu Xv : XFamily}
    (hu : u ∈ Delta σ S) (hv : v ∈ Delta σ S)
    (hXu : σ.toFun u = some Xu) (hXv : σ.toFun v = some Xv)
    (hx : x ∈ (Xu : Set VStar) \ (Xv : Set VStar)) : x ∈ Delta σ S :=
  DeltaMem.diff hu hv hXu hXv hx

/-- `Delta σ S` contains any `v ∈ σ.dom` with `σ(v) = (σ(u) \ A) ∪ B` for `u ∈ Delta σ S` and
finite `A, B ⊆ Delta σ S`. -/
theorem mem_delta_of_mod {σ : ForcingCond} {S : Set VStar} {u v : VStar} {Xu Xv : XFamily}
    (A B : Finset VStar) (hu : u ∈ Delta σ S)
    (hXu : σ.toFun u = some Xu) (hXv : σ.toFun v = some Xv)
    (hA : (A : Set VStar) ⊆ Delta σ S) (hB : (B : Set VStar) ⊆ Delta σ S)
    (heq : (Xv : Set VStar) = ((Xu : Set VStar) \ (A : Set VStar)) ∪ (B : Set VStar)) :
    v ∈ Delta σ S :=
  DeltaMem.mod A B hu hXu hXv (fun _ ha ↦ hA ha) (fun _ hb ↦ hB hb) heq

/-- Minimality of `Delta σ S` among sets closed under the three closure clauses. -/
theorem delta_subset_of_closed {σ : ForcingCond} {S W : Set VStar}
    (hseed : S ⊆ W)
    (hdiff : ∀ ⦃u v x : VStar⦄ ⦃Xu Xv : XFamily⦄,
      u ∈ W → v ∈ W → σ.toFun u = some Xu → σ.toFun v = some Xv →
      x ∈ (Xu : Set VStar) \ (Xv : Set VStar) → x ∈ W)
    (hmod : ∀ ⦃u v : VStar⦄ ⦃Xu Xv : XFamily⦄ (A B : Finset VStar),
      u ∈ W → σ.toFun u = some Xu → σ.toFun v = some Xv →
      (A : Set VStar) ⊆ W → (B : Set VStar) ⊆ W →
      (Xv : Set VStar) = ((Xu : Set VStar) \ (A : Set VStar)) ∪ (B : Set VStar) → v ∈ W) :
    Delta σ S ⊆ W := by
  intro x hx
  induction hx with
  | base h => exact hseed h
  | diff _ _ hXu hXv hx ihu ihv => exact hdiff ihu ihv hXu hXv hx
  | mod A B _ hXu hXv _ _ heq ihu ihA ihB =>
    exact hmod A B ihu hXu hXv (fun a ha ↦ ihA a ha) (fun b hb ↦ ihB b hb) heq

/-- Monotonicity of `Delta σ S` in the seed set `S`. -/
theorem delta_mono_seed {σ : ForcingCond} {S₁ S₂ : Set VStar} (h : S₁ ⊆ S₂) :
    Delta σ S₁ ⊆ Delta σ S₂ :=
  delta_subset_of_closed (h.trans (subset_delta σ S₂))
    (fun _ _ _ _ _ hu hv hXu hXv hx ↦ mem_delta_of_diff hu hv hXu hXv hx)
    (fun _ _ _ _ A B hu hXu hXv hA hB heq ↦ mem_delta_of_mod A B hu hXu hXv hA hB heq)

/-- Monotonicity of `DeltaList σ xs` when `xs` is contained in `ys`. -/
theorem deltaList_mono {σ : ForcingCond} {xs ys : List VStar} (h : ∀ x ∈ xs, x ∈ ys) :
    DeltaList σ xs ⊆ DeltaList σ ys :=
  delta_mono_seed fun x hx ↦ h x hx

@[simp]
theorem deltaList_nil (σ : ForcingCond) : DeltaList σ [] = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  have hsub : DeltaList σ [] ⊆ ∅ :=
    delta_subset_of_closed (fun _ h ↦ by simp at h)
      (fun _ _ _ _ _ hu ↦ False.elim hu) (fun _ _ _ _ _ _ hu ↦ False.elim hu)
  exact hsub hx

end DeltaClosure

section Goodness

/-- A list `xs` is `\mathsf{Good}_1(\sigma)` if `σ` is defined on all of `\Delta(σ; xs)` and
`\Delta(σ; xs)` is closed under arbitrary finite element removals and additions under `σ`. -/
def Good1 (σ : ForcingCond) (xs : List VStar) : Prop :=
  DeltaList σ xs ⊆ σ.dom ∧
  ∀ ⦃u : VStar⦄ ⦃Xu : XFamily⦄ (A B : Finset VStar),
    u ∈ DeltaList σ xs → σ.toFun u = some Xu →
    (A : Set VStar) ⊆ DeltaList σ xs → (B : Set VStar) ⊆ DeltaList σ xs →
    ∃ v ∈ DeltaList σ xs, ∃ Xv : XFamily,
      σ.toFun v = some Xv ∧
      (Xv : Set VStar) = ((Xu : Set VStar) \ (A : Set VStar)) ∪ (B : Set VStar)

/-- The empty list is `Good1 σ` for every condition `σ`. -/
theorem good1_nil (σ : ForcingCond) : Good1 σ [] := by
  refine ⟨by simp, fun u _ _ _ hu ↦ ?_⟩
  simp at hu

/-- `Good1` is preserved when passing to any sublist/subset of generators inside a `Good1` list. -/
theorem Good1.of_subset {σ : ForcingCond} {xs ys : List VStar} (hxs : Good1 σ xs)
    (hsub : ∀ y ∈ ys, y ∈ xs) : Good1 σ ys := by
  have hΔ : DeltaList σ ys ⊆ DeltaList σ xs := deltaList_mono hsub
  refine ⟨hΔ.trans hxs.1, fun u Xu A B hu hXu hA hB ↦ ?_⟩
  obtain ⟨v, hv_xs, Xv, hvX, heq⟩ :=
    hxs.2 A B (hΔ hu) hXu (hA.trans hΔ) (hB.trans hΔ)
  exact ⟨v, mem_delta_of_mod A B hu hXu hvX hA hB heq, Xv, hvX, heq⟩

/-- Invariance of `Good1 σ xs` under list membership equivalence. -/
theorem good1_congr {σ : ForcingCond} {xs ys : List VStar}
    (h : ∀ x : VStar, x ∈ xs ↔ x ∈ ys) : Good1 σ xs ↔ Good1 σ ys :=
  ⟨fun hxs ↦ hxs.of_subset fun y hy ↦ (h y).mpr hy,
   fun hys ↦ hys.of_subset fun x hx ↦ (h x).mp hx⟩

/-- Binary relation `u \in^\sigma v` (`v ∈ dom(σ)` and `u ∈ σ(v)`). -/
def sigmaMem (σ : ForcingCond) (u v : VStar) : Prop :=
  ∃ X : XFamily, σ.toFun v = some X ∧ u ∈ (X : Set VStar)

@[simp, grind =]
theorem sigmaMem_iff {σ : ForcingCond} {u v : VStar} :
    sigmaMem σ u v ↔ ∃ X : XFamily, σ.toFun v = some X ∧ u ∈ (X : Set VStar) :=
  Iff.rfl

private def subrelRelIsoCongr {r₁ r₂ : VStar → VStar → Prop} {S T : Set VStar} (hST : S = T)
    (hr : ∀ x ∈ S, ∀ y ∈ S, r₁ x y ↔ r₂ x y) :
    Subrel r₁ (· ∈ S) ≃r Subrel r₂ (· ∈ T) where
  toFun x := ⟨x.1, hST ▸ x.2⟩
  invFun y := ⟨y.1, hST.symm ▸ y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {a b} := (hr a.1 a.2 b.1 b.2).symm

private def subrelCongr {r : VStar → VStar → Prop} {S T : Set VStar} (hST : S = T) :
    Subrel r (· ∈ S) ≃r Subrel r (· ∈ T) :=
  subrelRelIsoCongr hST fun _ _ _ _ ↦ Iff.rfl

/-- A list `s` of pairs `(x_i, y_i)` is `\mathsf{Good}_2(\sigma)` if both projections are
`Good1 σ` and there is an `∈^σ`-isomorphism between `\Delta(σ; x⃗)` and `\Delta(σ; y⃗)` sending
each `x_i` to `y_i`. -/
def Good2 (σ : ForcingCond) (s : List (VStar × VStar)) : Prop :=
  Good1 σ (s.map Prod.fst) ∧ Good1 σ (s.map Prod.snd) ∧
  ∃ f : Subrel (sigmaMem σ) (· ∈ DeltaList σ (s.map Prod.fst)) ≃r
        Subrel (sigmaMem σ) (· ∈ DeltaList σ (s.map Prod.snd)),
    ∀ p ∈ s, ∀ (hp : p.1 ∈ DeltaList σ (s.map Prod.fst)),
      (f ⟨p.1, hp⟩).1 = p.2

/-- The empty pair list is `Good2 σ` for every condition `σ`. -/
theorem good2_nil (σ : ForcingCond) : Good2 σ [] := by
  refine ⟨good1_nil σ, good1_nil σ, RelIso.refl _, fun p hp ↦ ?_⟩
  simp at hp

/-- Symmetry of `Good2`: reversing every pair preserves `Good2`. -/
theorem Good2.symm {σ : ForcingCond} {s : List (VStar × VStar)} (h : Good2 σ s) :
    Good2 σ (s.map Prod.swap) := by
  rcases h with ⟨hx, hy, f, hf⟩
  have hfst : (s.map Prod.swap).map Prod.fst = s.map Prod.snd := by simp [Function.comp_def]
  have hsnd : (s.map Prod.swap).map Prod.snd = s.map Prod.fst := by simp [Function.comp_def]
  have hΔ1 : DeltaList σ ((s.map Prod.swap).map Prod.fst) = DeltaList σ (s.map Prod.snd) := by
    rw [hfst]
  have hΔ2 : DeltaList σ ((s.map Prod.swap).map Prod.snd) = DeltaList σ (s.map Prod.fst) := by
    rw [hsnd]
  refine ⟨hfst.symm ▸ hy, hsnd.symm ▸ hx,
    ((subrelCongr hΔ1).trans f.symm).trans (subrelCongr hΔ2.symm), fun q hq hq1 ↦ ?_⟩
  rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
  have hp1 : p.1 ∈ DeltaList σ (s.map Prod.fst) :=
    mem_deltaList_of_mem (List.mem_map.mpr ⟨p, hp, rfl⟩)
  have hfp := hf p hp hp1
  have hsub : (⟨p.2, hΔ1 ▸ hq1⟩ : {x // x ∈ DeltaList σ (s.map Prod.snd)}) = f ⟨p.1, hp1⟩ :=
    Subtype.ext hfp.symm
  change (f.symm ⟨p.2, hΔ1 ▸ hq1⟩).1 = p.1
  rw [hsub]
  simp

/-- Invariance of `Good2` under membership equivalence of pair lists. -/
theorem good2_congr {σ : ForcingCond} {s₁ s₂ : List (VStar × VStar)}
    (h : ∀ p : VStar × VStar, p ∈ s₁ ↔ p ∈ s₂) : Good2 σ s₁ ↔ Good2 σ s₂ := by
  have hfst : ∀ x, x ∈ s₁.map Prod.fst ↔ x ∈ s₂.map Prod.fst := fun x ↦ by
    simp only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨b, hb⟩ ↦ ⟨b, (h _).mp hb⟩, fun ⟨b, hb⟩ ↦ ⟨b, (h _).mpr hb⟩⟩
  have hsnd : ∀ y, y ∈ s₁.map Prod.snd ↔ y ∈ s₂.map Prod.snd := fun y ↦ by
    simp only [List.mem_map, Prod.exists, exists_eq_right]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, (h _).mp ha⟩, fun ⟨a, ha⟩ ↦ ⟨a, (h _).mpr ha⟩⟩
  have hΔ1 : DeltaList σ (s₁.map Prod.fst) = DeltaList σ (s₂.map Prod.fst) := by
    ext x; simp [hfst]
  have hΔ2 : DeltaList σ (s₁.map Prod.snd) = DeltaList σ (s₂.map Prod.snd) := by
    ext y; simp [hsnd]
  constructor
  · rintro ⟨hx, hy, f, hf⟩
    refine ⟨(good1_congr hfst).mp hx, (good1_congr hsnd).mp hy,
      ((subrelCongr hΔ1.symm).trans f).trans (subrelCongr hΔ2), fun p hp hp1 ↦ ?_⟩
    exact hf p ((h p).mpr hp) (hΔ1.symm ▸ hp1)
  · rintro ⟨hx, hy, f, hf⟩
    refine ⟨(good1_congr hfst).mpr hx, (good1_congr hsnd).mpr hy,
      ((subrelCongr hΔ1).trans f).trans (subrelCongr hΔ2.symm), fun p hp hp1 ↦ ?_⟩
    exact hf p ((h p).mp hp) (hΔ1 ▸ hp1)

/-- If `[a]` is `Good1 σ`, then `[(a, a)]` is `Good2 σ`. -/
theorem good2_singleton_self {σ : ForcingCond} {a : VStar} (ha : Good1 σ [a]) :
    Good2 σ [(a, a)] := by
  refine ⟨by simpa using ha, by simpa using ha, RelIso.refl _, fun p hp hp1 ↦ ?_⟩
  simp only [List.mem_singleton] at hp
  subst hp
  rfl

end Goodness

section FirstLemmaGood

/-- Extending a forcing condition `σ` to `τ ≤ σ` leaves `\Delta(σ; xs)` invariant when `xs` is
`Good1 σ`. -/
theorem deltaList_eq_of_le_of_good1 {σ τ : ForcingCond} {xs : List VStar}
    (hle : τ ≤ σ) (hgood : Good1 σ xs) :
    DeltaList τ xs = DeltaList σ xs := by
  refine Set.Subset.antisymm ?_ ?_
  · refine delta_subset_of_closed (subset_delta σ _) ?_ ?_
    · intro u v x Xu Xv hu hv hXu hXv hx
      obtain ⟨Xu', hXu'⟩ := ForcingCond.mem_dom_iff.mp (hgood.1 hu)
      obtain ⟨Xv', hXv'⟩ := ForcingCond.mem_dom_iff.mp (hgood.1 hv)
      have h1 : Xu' = Xu := Option.some.inj ((hle hXu').symm.trans hXu)
      have h2 : Xv' = Xv := Option.some.inj ((hle hXv').symm.trans hXv)
      exact mem_delta_of_diff hu hv hXu' hXv' (h1 ▸ h2 ▸ hx)
    · intro u v Xu Xv A B hu hXu hXv hA hB heq
      obtain ⟨Xu', hXu'⟩ := ForcingCond.mem_dom_iff.mp (hgood.1 hu)
      have h1 : Xu' = Xu := Option.some.inj ((hle hXu').symm.trans hXu)
      obtain ⟨v', hv', Xv', hv'X, heqv'⟩ := hgood.2 A B hu hXu' hA hB
      have hτv' : τ.toFun v' = some Xv' := hle hv'X
      have hX_eq : Xv' = Xv := SetLike.coe_injective (heqv'.trans (h1 ▸ heq.symm))
      have hv_eq : v = v' := τ.injOn_dom hXv (hX_eq ▸ hτv')
      exact hv_eq ▸ hv'
  · intro x hx
    induction hx with
    | base h => exact DeltaMem.base h
    | diff _ _ hXu hXv hmem ihu ihv => exact DeltaMem.diff ihu ihv (hle hXu) (hle hXv) hmem
    | mod A B _ hXu hXv _ _ heq ihu ihA ihB =>
      exact DeltaMem.mod A B ihu (hle hXu) (hle hXv) ihA ihB heq

/-- Persistence of `Good1` under forcing extension (`Lemma FirstLemmaGood`, first part). -/
theorem firstLemmaGood_good1 {σ τ : ForcingCond} {xs : List VStar}
    (hle : τ ≤ σ) (hgood : Good1 σ xs) : Good1 τ xs := by
  have hΔ : DeltaList τ xs = DeltaList σ xs := deltaList_eq_of_le_of_good1 hle hgood
  rw [Good1, hΔ]
  refine ⟨hgood.1.trans (ForcingCond.dom_mono hle), fun u Xu A B hu hτu hA hB ↦ ?_⟩
  obtain ⟨Xu', hσu⟩ := ForcingCond.mem_dom_iff.mp (hgood.1 hu)
  have hXeq : Xu' = Xu := Option.some.inj ((hle hσu).symm.trans hτu)
  obtain ⟨v, hv, Xv, hσv, heq⟩ := hgood.2 A B hu hσu hA hB
  exact ⟨v, hv, Xv, hle hσv, hXeq ▸ heq⟩

/-- Persistence of `Good2` under forcing extension (`Lemma FirstLemmaGood`, second part). -/
theorem firstLemmaGood_good2 {σ τ : ForcingCond} {s : List (VStar × VStar)}
    (hle : τ ≤ σ) (hgood : Good2 σ s) : Good2 τ s := by
  rcases hgood with ⟨hx, hy, f, hf⟩
  have hΔx : DeltaList τ (s.map Prod.fst) = DeltaList σ (s.map Prod.fst) :=
    deltaList_eq_of_le_of_good1 hle hx
  have hΔy : DeltaList τ (s.map Prod.snd) = DeltaList σ (s.map Prod.snd) :=
    deltaList_eq_of_le_of_good1 hle hy
  have hmem_x : ∀ u v : DeltaList σ (s.map Prod.fst),
      sigmaMem τ u.1 v.1 ↔ sigmaMem σ u.1 v.1 := fun u v ↦ by
    obtain ⟨X, hX⟩ := ForcingCond.mem_dom_iff.mp (hx.1 v.2)
    simp only [sigmaMem_iff]
    refine ⟨fun ⟨Y, hτY, huY⟩ ↦ ⟨X, hX, ?_⟩, fun ⟨Y, hσY, huY⟩ ↦ ⟨X, hle hX, ?_⟩⟩
    · have hXY : Y = X := Option.some.inj (hτY.symm.trans (hle hX))
      exact hXY ▸ huY
    · have hXY : Y = X := Option.some.inj (hσY.symm.trans hX)
      exact hXY ▸ huY
  have hmem_y : ∀ u v : DeltaList σ (s.map Prod.snd),
      sigmaMem τ u.1 v.1 ↔ sigmaMem σ u.1 v.1 := fun u v ↦ by
    obtain ⟨Y, hY⟩ := ForcingCond.mem_dom_iff.mp (hy.1 v.2)
    simp only [sigmaMem_iff]
    refine ⟨fun ⟨Z, hτZ, huZ⟩ ↦ ⟨Y, hY, ?_⟩, fun ⟨Z, hσZ, huZ⟩ ↦ ⟨Y, hle hY, ?_⟩⟩
    · have hYZ : Z = Y := Option.some.inj (hτZ.symm.trans (hle hY))
      exact hYZ ▸ huZ
    · have hYZ : Z = Y := Option.some.inj (hσZ.symm.trans hY)
      exact hYZ ▸ huZ
  let e1 : Subrel (sigmaMem τ) (· ∈ DeltaList τ (s.map Prod.fst)) ≃r
      Subrel (sigmaMem σ) (· ∈ DeltaList σ (s.map Prod.fst)) :=
    subrelRelIsoCongr hΔx fun a ha b hb ↦ hmem_x ⟨a, hΔx ▸ ha⟩ ⟨b, hΔx ▸ hb⟩
  let e2 : Subrel (sigmaMem σ) (· ∈ DeltaList σ (s.map Prod.snd)) ≃r
      Subrel (sigmaMem τ) (· ∈ DeltaList τ (s.map Prod.snd)) :=
    subrelRelIsoCongr hΔy.symm fun a ha b hb ↦ (hmem_y ⟨a, ha⟩ ⟨b, hb⟩).symm
  refine ⟨firstLemmaGood_good1 hle hx, firstLemmaGood_good1 hle hy, (e1.trans f).trans e2,
    fun p hp hp1 ↦ hf p hp (hΔx ▸ hp1)⟩

end FirstLemmaGood

section ZerothLemmaGood

/-- Partition an infinite subset `S ⊆ VStar` into countably many pairwise disjoint infinite
subsets `C i` and a disjoint infinite remainder `rem`. -/
theorem exists_infinite_partition {S : Set VStar} (hS : S.Infinite) :
    ∃ (C : ℕ → Set VStar) (rem : Set VStar),
      (∀ i, (C i).Infinite) ∧ (∀ i, C i ⊆ S) ∧
      (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧
      rem ⊆ S ∧ rem.Infinite ∧ (∀ i, Disjoint (C i) rem) := by
  have : Infinite ↥S := hS.to_subtype
  let f := Infinite.natEmbedding ↥S
  let C : ℕ → Set VStar := fun i ↦ {x | ∃ j : ℕ, (f (2 * Nat.pair i j)).1 = x}
  let rem : Set VStar := {x | ∃ m : ℕ, (f (2 * m + 1)).1 = x}
  refine ⟨C, rem, fun i ↦ ?_, fun i x ⟨j, hj⟩ ↦ hj ▸ (f _).2, fun i j hij ↦ ?_,
    fun x ⟨m, hm⟩ ↦ hm ▸ (f _).2, ?_, fun i ↦ ?_⟩
  · refine Set.infinite_of_injective_forall_mem (f := fun j : ℕ ↦ (f (2 * Nat.pair i j)).1)
      (fun j₁ j₂ heq ↦ ?_) (fun j ↦ ⟨j, rfl⟩)
    have hidx : 2 * Nat.pair i j₁ = 2 * Nat.pair i j₂ := f.injective (Subtype.ext heq)
    have hp : Nat.pair i j₁ = Nat.pair i j₂ := by omega
    exact (Nat.pair_eq_pair.mp hp).2
  · rw [Set.disjoint_left]
    rintro x ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩
    have hidx : 2 * Nat.pair i j₁ = 2 * Nat.pair j j₂ :=
      f.injective (Subtype.ext (hj₁.trans hj₂.symm))
    have hp : Nat.pair i j₁ = Nat.pair j j₂ := by omega
    exact hij (Nat.pair_eq_pair.mp hp).1
  · refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ ↦ (f (2 * m + 1)).1)
      (fun m₁ m₂ heq ↦ ?_) (fun m ↦ ⟨m, rfl⟩)
    have hidx : 2 * m₁ + 1 = 2 * m₂ + 1 := f.injective (Subtype.ext heq)
    omega
  · rw [Set.disjoint_left]
    rintro x ⟨j, hj⟩ ⟨m, hm⟩
    have hidx : 2 * Nat.pair i j = 2 * m + 1 := f.injective (Subtype.ext (hj.trans hm.symm))
    omega

/-- Extract an injection `ℕ ↪ VStar` landing inside an infinite subset `S ⊆ VStar`. -/
theorem exists_nat_injection_of_infinite {S : Set VStar} (hS : S.Infinite) :
    ∃ g : ℕ ↪ VStar, ∀ n, g n ∈ S := by
  have : Infinite ↥S := hS.to_subtype
  let f := Infinite.natEmbedding ↥S
  exact ⟨⟨fun n ↦ (f n).1, fun a b h ↦ f.injective (Subtype.ext h)⟩, fun n ↦ (f n).2⟩

/-- Explicit injection `VStar ↪ ℕ`. -/
noncomputable def encVStar : VStar ↪ ℕ where
  toFun := fun u ↦ Encodable.encode u.idx
  inj' := fun _ _ h ↦ VStar.ext (Encodable.encode_inj.mp h)

private noncomputable def encXFamily : XFamily ↪ ℕ where
  toFun := fun X ↦ by
    classical
    exact Encodable.encode (X.isInXFamily.toFinset.image encVStar)
  inj' := fun X Y h ↦ by
    classical
    have hfin : X.isInXFamily.toFinset.image encVStar = Y.isInXFamily.toFinset.image encVStar :=
      Encodable.encode_inj.mp h
    have hfin' : X.isInXFamily.toFinset = Y.isInXFamily.toFinset :=
      Finset.image_injective encVStar.injective hfin
    have hsymm : symmDiff (X : Set VStar) xZero = symmDiff (Y : Set VStar) xZero := by
      change symmDiff X.carrier xZero = symmDiff Y.carrier xZero
      rw [← Set.Finite.coe_toFinset X.isInXFamily, ← Set.Finite.coe_toFinset Y.isInXFamily]
      exact congrArg (fun s : Finset VStar ↦ (s : Set VStar)) hfin'
    refine SetLike.coe_injective (Set.ext fun u ↦ ?_)
    have hu := Set.ext_iff.mp hsymm u
    by_cases h0 : u ∈ xZero <;> simp_all [Set.mem_symmDiff]

private structure StageApprox (σ : ForcingCond) (C D : ℕ → Set VStar) (E : Set VStar) (n : ℕ) where
  toFun : VStar → Option XFamily
  injOn_dom : ∀ ⦃u₁ u₂ : VStar⦄ ⦃X : XFamily⦄,
    toFun u₁ = some X → toFun u₂ = some X → u₁ = u₂
  self_mem : ∀ ⦃u : VStar⦄ ⦃X : XFamily⦄, toFun u = some X → u ∈ (X : Set VStar)
  ext_sigma : ∀ ⦃u : VStar⦄ ⦃X : XFamily⦄, σ.toFun u = some X → toFun u = some X
  dom_sub : ∀ ⦃u : VStar⦄ ⦃X : XFamily⦄, toFun u = some X →
    u ∈ σ.dom ∪ E ∪ (⋃ i ≤ n, C i) ∪ (⋃ i ≤ n, D i)
  union_sub : ∀ ⦃u : VStar⦄ ⦃X : XFamily⦄, toFun u = some X →
    (X : Set VStar) ⊆ σ.unionImages ∪ (⋃ i ≤ n, D i)
  inter_sup : ∀ ⦃z : VStar⦄, z ∈ σ.interImages → z ∉ σ.dom → (∀ i ≤ n, z ∉ C i) →
    ∀ ⦃u : VStar⦄ ⦃X : XFamily⦄, toFun u = some X → z ∈ (X : Set VStar)

private theorem exists_nextStageApprox (σ : ForcingCond)
    (hdom_ne : σ.dom.Nonempty)
    (C D : ℕ → Set VStar)
    (hC_inf : ∀ i, (C i).Infinite) (hC_sub : ∀ i, C i ⊆ σ.interImages \ σ.dom)
    (hC_disj : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hD_inf : ∀ i, (D i).Infinite) (hD_sub : ∀ i, D i ⊆ σ.unionImagesᶜ)
    (hD_disj : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (n : ℕ)
    (τ : StageApprox σ C D
      {x | ∃ u v Xu Xv, σ.toFun u = some Xu ∧ σ.toFun v = some Xv ∧
        x ∈ (Xu : Set VStar) \ (Xv : Set VStar)} n) :
    ∃ τ' : StageApprox σ C D
        {x | ∃ u v Xu Xv, σ.toFun u = some Xu ∧ σ.toFun v = some Xv ∧
          x ∈ (Xu : Set VStar) \ (Xv : Set VStar)} (n + 1),
      (∀ ⦃u : VStar⦄ ⦃X : XFamily⦄, τ.toFun u = some X → τ'.toFun u = some X) ∧
      (∀ ⦃u v : VStar⦄ ⦃Xu Xv : XFamily⦄, τ.toFun u = some Xu → τ.toFun v = some Xv →
        ∀ x ∈ (Xu : Set VStar) \ (Xv : Set VStar), (τ'.toFun x).isSome) ∧
      (∀ ⦃u : VStar⦄ ⦃Xu : XFamily⦄ (A B : Finset VStar),
        τ.toFun u = some Xu → (∀ a ∈ A, (τ.toFun a).isSome) → (∀ b ∈ B, (τ.toFun b).isSome) →
        ∃ v : VStar, ∃ Xv : XFamily, τ'.toFun v = some Xv ∧
          (Xv : Set VStar) = ((Xu : Set VStar) \ (A : Set VStar)) ∪ (B : Set VStar)) := by
  classical
  let E : Set VStar := {x | ∃ u v Xu Xv, σ.toFun u = some Xu ∧ σ.toFun v = some Xv ∧
    x ∈ (Xu : Set VStar) \ (Xv : Set VStar)}
  have hE_sub : E ⊆ σ.unionImages := by
    rintro x ⟨u, _, Xu, _, hXu, _, hx, _⟩
    exact ⟨u, Xu, hXu, hx⟩
  have hE_disj_inter : Disjoint E σ.interImages := by
    rw [Set.disjoint_left]
    rintro x ⟨_, v, _, Xv, _, hXv, _, hnx⟩ hx_inter
    exact hnx (hx_inter hXv)
  have hCD_disj : ∀ i j, Disjoint (C i) (D j) := fun i j ↦ by
    rw [Set.disjoint_left]
    intro x hxC hxD
    exact (hD_sub j hxD) (σ.interImages_subset_unionImages hdom_ne (hC_sub i hxC).1)
  have hC_disj_domBase : ∀ k > n,
      Disjoint (C k) (σ.dom ∪ E ∪ (⋃ i ≤ n, C i) ∪ (⋃ i ≤ n, D i)) := fun k hk ↦ by
    rw [Set.disjoint_left]
    intro x hxC hmem
    rcases hmem with ((hx_dom | hx_E) | hx_Crep) | hx_Drep
    · exact (hC_sub k hxC).2 hx_dom
    · exact (Set.disjoint_left.mp hE_disj_inter hx_E) (hC_sub k hxC).1
    · rcases Set.mem_iUnion₂.mp hx_Crep with ⟨i, hi, hxCi⟩
      exact Set.disjoint_left.mp (hC_disj k i (by omega)) hxC hxCi
    · rcases Set.mem_iUnion₂.mp hx_Drep with ⟨j, _, hxDj⟩
      exact Set.disjoint_left.mp (hCD_disj k j) hxC hxDj
  have hD_disj_domBase : ∀ k > n,
      Disjoint (D k) (σ.dom ∪ E ∪ (⋃ i ≤ n, C i) ∪ (⋃ i ≤ n, D i)) := fun k hk ↦ by
    rw [Set.disjoint_left]
    intro x hxD hmem
    rcases hmem with ((hx_dom | hx_E) | hx_Crep) | hx_Drep
    · exact (hD_sub k hxD) (σ.dom_subset_unionImages hx_dom)
    · exact (hD_sub k hxD) (hE_sub hx_E)
    · rcases Set.mem_iUnion₂.mp hx_Crep with ⟨i, _, hxCi⟩
      exact Set.disjoint_left.mp (hCD_disj i k) hxCi hxD
    · rcases Set.mem_iUnion₂.mp hx_Drep with ⟨j, hj, hxDj⟩
      exact Set.disjoint_left.mp (hD_disj k j (by omega)) hxD hxDj
  have hC1_disj_tauDom : ∀ x X, τ.toFun x = some X → x ∉ C (n + 1) := fun x X hx hxC ↦
    Set.disjoint_left.mp (hC_disj_domBase (n + 1) (Nat.lt_succ_self n)) hxC (τ.dom_sub hx)
  have hD1_disj_tauDom : ∀ x X, τ.toFun x = some X → x ∉ D (n + 1) := fun x X hx hxD ↦
    Set.disjoint_left.mp (hD_disj_domBase (n + 1) (Nat.lt_succ_self n)) hxD (τ.dom_sub hx)
  have hD1_disj_tauUnion : ∀ u X, τ.toFun u = some X → ∀ z ∈ D (n + 1), z ∉ (X : Set VStar) := by
    intro u X hu z hzD hzX
    rcases τ.union_sub hu hzX with hzU | hzDrep
    · exact (hD_sub (n + 1) hzD) hzU
    · rcases Set.mem_iUnion₂.mp hzDrep with ⟨i, hi, hzDi⟩
      exact Set.disjoint_left.mp (hD_disj (n + 1) i (by omega)) hzD hzDi
  obtain ⟨w₀, hw₀⟩ := id hdom_ne
  obtain ⟨W₀, hW₀⟩ := ForcingCond.mem_dom_iff.mp hw₀
  have hτW₀ : τ.toFun w₀ = some W₀ := τ.ext_sigma hW₀
  let enumC := Classical.choose (exists_nat_injection_of_infinite (hC_inf (n + 1)))
  have henumC : ∀ k, enumC k ∈ C (n + 1) :=
    Classical.choose_spec (exists_nat_injection_of_infinite (hC_inf (n + 1)))
  let enumD := Classical.choose (exists_nat_injection_of_infinite (hD_inf (n + 1)))
  have henumD : ∀ k, enumD k ∈ D (n + 1) :=
    Classical.choose_spec (exists_nat_injection_of_infinite (hD_inf (n + 1)))
  let isPart1 : VStar → Prop := fun x ↦
    (τ.toFun x).isNone ∧
    ∃ u v : VStar, ∃ Xu Xv : XFamily,
      τ.toFun u = some Xu ∧ τ.toFun v = some Xv ∧ x ∈ (Xu : Set VStar) \ (Xv : Set VStar)
  have hpart1_mem : ∀ {x}, isPart1 x →
      x ∈ σ.dom ∪ E ∪ (⋃ i ≤ n, C i) ∪ (⋃ i ≤ n, D i) := by
    rintro x ⟨_, u, v, Xu, Xv, hu, hv, hxXu, hnxXv⟩
    rcases τ.union_sub hu hxXu with hx_union | hx_Drep
    · by_cases hx_inter : x ∈ σ.interImages
      · by_cases hx_dom : x ∈ σ.dom
        · exact Or.inl (Or.inl (Or.inl hx_dom))
        · by_cases hx_Crep : ∃ i ≤ n, x ∈ C i
          · exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr
              ⟨hx_Crep.choose, hx_Crep.choose_spec.1, hx_Crep.choose_spec.2⟩))
          · push Not at hx_Crep
            exact absurd (τ.inter_sup hx_inter hx_dom hx_Crep hv) hnxXv
      · simp only [ForcingCond.mem_interImages_iff, not_forall] at hx_inter
        obtain ⟨v', Xv', hv', hnx'⟩ := hx_inter
        rcases hx_union with ⟨u', Xu', hu', hx'⟩
        exact Or.inl (Or.inl (Or.inr ⟨u', v', Xu', Xv', hu', hv', hx', hnx'⟩))
    · exact Or.inr hx_Drep
  let zOf : VStar → VStar := fun x ↦ enumD (encVStar x)
  have hzOf_inj : Function.Injective zOf := fun x₁ x₂ h ↦ encVStar.injective (enumD.injective h)
  have hzOf_mem : ∀ x, zOf x ∈ D (n + 1) := fun x ↦ henumD (encVStar x)
  let part1Val : VStar → XFamily := fun x ↦ insertX x (insertX (zOf x) W₀)
  let isPart2Val : XFamily → Prop := fun X ↦
    (∀ u : VStar, τ.toFun u ≠ some X) ∧
    ∃ (u : VStar) (Xu : XFamily) (A B : Finset VStar),
      τ.toFun u = some Xu ∧ (∀ a ∈ A, (τ.toFun a).isSome) ∧ (∀ b ∈ B, (τ.toFun b).isSome) ∧
      X = editX Xu A B
  let wOf : XFamily → VStar := fun X ↦ enumC (encXFamily X)
  have hwOf_inj : Function.Injective wOf := fun X₁ X₂ h ↦ encXFamily.injective (enumC.injective h)
  have hwOf_mem : ∀ X, wOf X ∈ C (n + 1) := fun X ↦ henumC (encXFamily X)
  let toFun' : VStar → Option XFamily := fun y ↦
    if _hy1 : isPart1 y then some (part1Val y)
    else if _hy2 : ∃ X : XFamily, isPart2Val X ∧ y = wOf X then
      some (Classical.choose _hy2)
    else τ.toFun y
  have hpart2_spec : ∀ {y : VStar} (hy : ∃ X : XFamily, isPart2Val X ∧ y = wOf X),
      isPart2Val (Classical.choose hy) ∧ y = wOf (Classical.choose hy) :=
    fun hy ↦ Classical.choose_spec hy
  have hpart2_unique : ∀ {X : XFamily}, toFun' (wOf X) = some X ↔ isPart2Val X := by
    intro X
    have hnot1 : ¬ isPart1 (wOf X) := fun h1 ↦
      Set.disjoint_left.mp (hC_disj_domBase (n + 1) (Nat.lt_succ_self n)) (hwOf_mem X)
        (hpart1_mem h1)
    simp only [toFun', hnot1, ↓reduceDIte]
    split_ifs with hy2
    · constructor
      · intro heq
        have hX := Option.some.inj heq
        exact hX ▸ (hpart2_spec hy2).1
      · intro hX
        have hspec := hpart2_spec hy2
        have hweq : Classical.choose hy2 = X := hwOf_inj hspec.2.symm
        simp [hweq]
    · constructor
      · intro heq
        exact absurd (hwOf_mem X) (fun hc ↦ hC1_disj_tauDom (wOf X) X heq hc)
      · intro hX
        exact absurd ⟨X, hX, rfl⟩ hy2
  have htoFun_cases : ∀ {y : VStar} {Y : XFamily}, toFun' y = some Y →
      (isPart1 y ∧ Y = part1Val y) ∨
      (isPart2Val Y ∧ y = wOf Y) ∨
      (τ.toFun y = some Y) := by
    intro y Y hy
    dsimp only [toFun'] at hy
    split_ifs at hy with h1 h2
    · exact Or.inl ⟨h1, (Option.some.inj hy).symm⟩
    · right; left
      have hspec := hpart2_spec h2
      have hY : Classical.choose h2 = Y := Option.some.inj hy
      exact hY ▸ hspec
    · right; right; exact hy
  have hpart2_no_D1 : ∀ {X : XFamily}, isPart2Val X → ∀ z ∈ D (n + 1), z ∉ (X : Set VStar) := by
    rintro X ⟨_, u, Xu, A, B, hu, _, hB, rfl⟩ z hzD hzX
    rcases hzX with ⟨hzXu, _⟩ | hzB
    · exact hD1_disj_tauUnion u Xu hu z hzD hzXu
    · have hz_mem : z ∈ B := hzB
      obtain ⟨Xb, hXb⟩ := Option.isSome_iff_exists.mp (hB z hz_mem)
      exact hD1_disj_tauDom z Xb hXb hzD
  let hstage : StageApprox σ C D E (n + 1) :=
    { toFun := toFun'
      injOn_dom := by
        intro y₁ y₂ Y h₁ h₂
        rcases htoFun_cases h₁ with ⟨hp1, heq1⟩ | ⟨hp2, hy1⟩ | hτ1 <;>
          rcases htoFun_cases h₂ with ⟨hq1, heq2⟩ | ⟨hq2, hy2⟩ | hτ2
        · have hz1 : zOf y₁ ∈ (part1Val y₁ : Set VStar) := by simp [part1Val]
          have hz1' : zOf y₁ ∈ (part1Val y₂ : Set VStar) := heq2 ▸ heq1 ▸ hz1
          simp only [part1Val, coe_insertX, Set.mem_insert_iff] at hz1'
          rcases hz1' with heqz | hzy | hzW
          · exact absurd (heqz ▸ hzOf_mem y₁) fun hd ↦
              Set.disjoint_left.mp (hD_disj_domBase (n + 1) (Nat.lt_succ_self n)) hd
                (hpart1_mem hq1)
          · exact hzOf_inj hzy
          · exact absurd (hzOf_mem y₁) (fun hd ↦ hD1_disj_tauUnion w₀ W₀ hτW₀ _ hd hzW)
        · have hz1 : zOf y₁ ∈ (Y : Set VStar) := heq1 ▸ by simp [part1Val]
          exact absurd hz1 (hpart2_no_D1 hq2 (zOf y₁) (hzOf_mem y₁))
        · have hz1 : zOf y₁ ∈ (Y : Set VStar) := heq1 ▸ by simp [part1Val]
          exact absurd hz1 (hD1_disj_tauUnion y₂ Y hτ2 (zOf y₁) (hzOf_mem y₁))
        · have hz2 : zOf y₂ ∈ (Y : Set VStar) := heq2 ▸ by simp [part1Val]
          exact absurd hz2 (hpart2_no_D1 hp2 (zOf y₂) (hzOf_mem y₂))
        · exact hy1.trans hy2.symm
        · exact absurd hτ2 (hp2.1 y₂)
        · have hz2 : zOf y₂ ∈ (Y : Set VStar) := heq2 ▸ by simp [part1Val]
          exact absurd hz2 (hD1_disj_tauUnion y₁ Y hτ1 (zOf y₂) (hzOf_mem y₂))
        · exact absurd hτ1 (hq2.1 y₁)
        · exact τ.injOn_dom hτ1 hτ2
      self_mem := by
        intro y Y hy
        rcases htoFun_cases hy with ⟨_, rfl⟩ | ⟨⟨_, u, Xu, A, B, hu, hA, _, rfl⟩, rfl⟩ | hτ
        · simp [part1Val]
        · left
          refine ⟨?_, ?_⟩
          · refine τ.inter_sup (hC_sub (n + 1) (hwOf_mem _)).1 (hC_sub (n + 1) (hwOf_mem _)).2
              (fun i hi hc ↦ Set.disjoint_left.mp (hC_disj (n + 1) i (by omega))
                (hwOf_mem _) hc) hu
          · intro hmemA
            obtain ⟨Xa, hXa⟩ := Option.isSome_iff_exists.mp (hA _ hmemA)
            exact hC1_disj_tauDom _ Xa hXa (hwOf_mem _)
        · exact τ.self_mem hτ
      ext_sigma := by
        intro u X hu
        have hτu : τ.toFun u = some X := τ.ext_sigma hu
        have hnot1 : ¬ isPart1 u := fun ⟨hnone, _⟩ ↦ by simp [hτu] at hnone
        have hnot2 : ¬ ∃ Y, isPart2Val Y ∧ u = wOf Y := fun ⟨Y, _, heq⟩ ↦
          hC1_disj_tauDom u X hτu (heq ▸ hwOf_mem Y)
        simp [toFun', hnot1, hnot2, hτu]
      dom_sub := by
        intro u X hu
        rcases htoFun_cases hu with ⟨hp1, rfl⟩ | ⟨_, rfl⟩ | hτ
        · have hsub := hpart1_mem hp1
          rcases hsub with ((h | h) | h) | h
          · exact Or.inl (Or.inl (Or.inl h))
          · exact Or.inl (Or.inl (Or.inr h))
          · exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr
              ⟨_, Nat.le_succ_of_le (Set.mem_iUnion₂.mp h).choose_spec.1,
                (Set.mem_iUnion₂.mp h).choose_spec.2⟩))
          · exact Or.inr (Set.mem_iUnion₂.mpr
              ⟨_, Nat.le_succ_of_le (Set.mem_iUnion₂.mp h).choose_spec.1,
                (Set.mem_iUnion₂.mp h).choose_spec.2⟩)
        · exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨n + 1, le_rfl, hwOf_mem X⟩))
        · rcases τ.dom_sub hτ with ((h | h) | h) | h
          · exact Or.inl (Or.inl (Or.inl h))
          · exact Or.inl (Or.inl (Or.inr h))
          · exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr
              ⟨_, Nat.le_succ_of_le (Set.mem_iUnion₂.mp h).choose_spec.1,
                (Set.mem_iUnion₂.mp h).choose_spec.2⟩))
          · exact Or.inr (Set.mem_iUnion₂.mpr
              ⟨_, Nat.le_succ_of_le (Set.mem_iUnion₂.mp h).choose_spec.1,
                (Set.mem_iUnion₂.mp h).choose_spec.2⟩)
      union_sub := by
        intro u X hu z hzX
        rcases htoFun_cases hu with ⟨hp1, rfl⟩ | ⟨⟨_, v, Xv, A, B, hv, _, hB, rfl⟩, rfl⟩ | hτ
        · simp only [part1Val, coe_insertX, Set.mem_insert_iff] at hzX
          rcases hzX with rfl | rfl | hzW₀
          · rcases hpart1_mem hp1 with ((hz_dom | hz_E) | hz_Crep) | hz_Drep
            · exact Or.inl (σ.dom_subset_unionImages hz_dom)
            · exact Or.inl (hE_sub hz_E)
            · rcases Set.mem_iUnion₂.mp hz_Crep with ⟨i, _, hzCi⟩
              exact Or.inl (σ.interImages_subset_unionImages hdom_ne (hC_sub i hzCi).1)
            · rcases Set.mem_iUnion₂.mp hz_Drep with ⟨i, hi, hzDi⟩
              exact Or.inr (Set.mem_iUnion₂.mpr ⟨i, Nat.le_succ_of_le hi, hzDi⟩)
          · exact Or.inr (Set.mem_iUnion₂.mpr ⟨n + 1, le_rfl, hzOf_mem u⟩)
          · rcases τ.union_sub hτW₀ hzW₀ with h | h
            · exact Or.inl h
            · rcases Set.mem_iUnion₂.mp h with ⟨i, hi, hzi⟩
              exact Or.inr (Set.mem_iUnion₂.mpr ⟨i, Nat.le_succ_of_le hi, hzi⟩)
        · rcases hzX with ⟨hzXv, _⟩ | hzB
          · rcases τ.union_sub hv hzXv with h | h
            · exact Or.inl h
            · rcases Set.mem_iUnion₂.mp h with ⟨i, hi, hzi⟩
              exact Or.inr (Set.mem_iUnion₂.mpr ⟨i, Nat.le_succ_of_le hi, hzi⟩)
          · obtain ⟨Xb, hXb⟩ := Option.isSome_iff_exists.mp (hB z (Finset.mem_coe.mp hzB))
            rcases τ.union_sub hXb (τ.self_mem hXb) with h | h
            · exact Or.inl h
            · rcases Set.mem_iUnion₂.mp h with ⟨i, hi, hzi⟩
              exact Or.inr (Set.mem_iUnion₂.mpr ⟨i, Nat.le_succ_of_le hi, hzi⟩)
        · rcases τ.union_sub hτ hzX with h | h
          · exact Or.inl h
          · rcases Set.mem_iUnion₂.mp h with ⟨i, hi, hzi⟩
            exact Or.inr (Set.mem_iUnion₂.mpr ⟨i, Nat.le_succ_of_le hi, hzi⟩)
      inter_sup := by
        intro z hz_inter hz_ndom hz_nC u X hu
        have hz_nCn : ∀ i ≤ n, z ∉ C i := fun i hi ↦ hz_nC i (Nat.le_succ_of_le hi)
        rcases htoFun_cases hu with ⟨_, rfl⟩ | ⟨⟨_, v, Xv, A, B, hv, hA, _, rfl⟩, rfl⟩ | hτ
        · right; right
          exact τ.inter_sup hz_inter hz_ndom hz_nCn hτW₀
        · left
          refine ⟨τ.inter_sup hz_inter hz_ndom hz_nCn hv, fun hzA ↦ ?_⟩
          obtain ⟨Xa, hXa⟩ := Option.isSome_iff_exists.mp (hA z (Finset.mem_coe.mp hzA))
          rcases τ.dom_sub hXa with ((hz_d | hz_e) | hz_c) | hz_drep
          · exact hz_ndom hz_d
          · exact Set.disjoint_left.mp hE_disj_inter hz_e hz_inter
          · rcases Set.mem_iUnion₂.mp hz_c with ⟨i, hi, hzi⟩
            exact hz_nC i (Nat.le_succ_of_le hi) hzi
          · rcases Set.mem_iUnion₂.mp hz_drep with ⟨j, _, hzj⟩
            exact (hD_sub j hzj) (σ.interImages_subset_unionImages hdom_ne hz_inter)
        · exact τ.inter_sup hz_inter hz_ndom hz_nCn hτ }
  refine ⟨hstage, ?_, ?_, ?_⟩
  · intro u X hu
    have hnot1 : ¬ isPart1 u := fun ⟨hnone, _⟩ ↦ by simp [hu] at hnone
    have hnot2 : ¬ ∃ Y, isPart2Val Y ∧ u = wOf Y := fun ⟨Y, _, heq⟩ ↦
      hC1_disj_tauDom u X hu (heq ▸ hwOf_mem Y)
    change toFun' u = some X
    simp [toFun', hnot1, hnot2, hu]
  · intro u v Xu Xv hu hv x hx
    by_cases hτx : (τ.toFun x).isSome
    · obtain ⟨Xx, hXx⟩ := Option.isSome_iff_exists.mp hτx
      have hnot1 : ¬ isPart1 x := fun ⟨hnone, _⟩ ↦ by simp [hXx] at hnone
      have hnot2 : ¬ ∃ Y, isPart2Val Y ∧ x = wOf Y := fun ⟨Y, _, heq⟩ ↦
        hC1_disj_tauDom x Xx hXx (heq ▸ hwOf_mem Y)
      have heq' : hstage.toFun x = some Xx := by
        change toFun' x = some Xx; simp [toFun', hnot1, hnot2, hXx]
      simp [heq']
    · have hp1 : isPart1 x :=
        ⟨by cases h : τ.toFun x <;> simp_all, u, v, Xu, Xv, hu, hv, hx⟩
      have heq' : hstage.toFun x = some (part1Val x) := by
        change toFun' x = some (part1Val x); simp [toFun', hp1]
      simp [heq']
  · intro u Xu A B hu hA hB
    let Xv := editX Xu A B
    by_cases hex : ∃ v : VStar, τ.toFun v = some Xv
    · obtain ⟨v, hv⟩ := hex
      have hnot1 : ¬ isPart1 v := fun ⟨hnone, _⟩ ↦ by simp [hv] at hnone
      have hnot2 : ¬ ∃ Y, isPart2Val Y ∧ v = wOf Y := fun ⟨Y, _, heq⟩ ↦
        hC1_disj_tauDom v Xv hv (heq ▸ hwOf_mem Y)
      have hv' : hstage.toFun v = some Xv := by
        change toFun' v = some Xv; simp [toFun', hnot1, hnot2, hv]
      exact ⟨v, Xv, hv', rfl⟩
    · push Not at hex
      have hp2 : isPart2Val Xv := ⟨hex, u, Xu, A, B, hu, hA, hB, rfl⟩
      exact ⟨wOf Xv, Xv, hpart2_unique.mpr hp2, rfl⟩

private noncomputable def buildStageSeq (σ : ForcingCond) (hdom_ne : σ.dom.Nonempty)
    (C D : ℕ → Set VStar)
    (hC_inf : ∀ i, (C i).Infinite) (hC_sub : ∀ i, C i ⊆ σ.interImages \ σ.dom)
    (hC_disj : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hD_inf : ∀ i, (D i).Infinite) (hD_sub : ∀ i, D i ⊆ σ.unionImagesᶜ)
    (hD_disj : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (stage0 : StageApprox σ C D
      {x | ∃ u v Xu Xv, σ.toFun u = some Xu ∧ σ.toFun v = some Xv ∧
        x ∈ (Xu : Set VStar) \ (Xv : Set VStar)} 0) :
    (n : ℕ) → StageApprox σ C D
      {x | ∃ u v Xu Xv, σ.toFun u = some Xu ∧ σ.toFun v = some Xv ∧
        x ∈ (Xu : Set VStar) \ (Xv : Set VStar)} n
  | 0 => stage0
  | n + 1 => Classical.choose (exists_nextStageApprox σ hdom_ne C D hC_inf hC_sub hC_disj hD_inf
      hD_sub hD_disj n (buildStageSeq σ hdom_ne C D hC_inf hC_sub hC_disj hD_inf hD_sub hD_disj
        stage0 n))

private theorem zerothLemmaGood_of_mem_dom (σ : ForcingCond) {y : VStar} (hy : y ∈ σ.dom) :
    ∃ τ : ForcingCond, y ∈ τ.dom ∧ τ ≤ σ ∧
      ∀ xs : List VStar, (∀ x ∈ xs, x ∈ τ.dom) → Good1 τ xs := by
  classical
  have hdom_ne : σ.dom.Nonempty := ⟨y, hy⟩
  obtain ⟨C, remC, hC_inf, hC_sub, hC_disj, hremC_sub, hremC_inf, hC_disj_rem⟩ :=
    exists_infinite_partition σ.infinite_interImages_sdiff_dom
  obtain ⟨D, remD, hD_inf, hD_sub, hD_disj, hremD_sub, hremD_inf, hD_disj_rem⟩ :=
    exists_infinite_partition σ.infinite_compl_unionImages
  let E : Set VStar := {x | ∃ u v Xu Xv, σ.toFun u = some Xu ∧ σ.toFun v = some Xv ∧
    x ∈ (Xu : Set VStar) \ (Xv : Set VStar)}
  have hE_disj_inter : Disjoint E σ.interImages := by
    rw [Set.disjoint_left]
    rintro x ⟨_, v, _, Xv, _, hXv, _, hnx⟩ hx_inter
    exact hnx (hx_inter hXv)
  let stage0 : StageApprox σ C D E 0 :=
    { toFun := σ.toFun
      injOn_dom := σ.injOn_dom
      self_mem := σ.self_mem
      ext_sigma := fun _ _ h ↦ h
      dom_sub := fun u X h ↦ Or.inl (Or.inl (Or.inl (ForcingCond.mem_dom_iff.mpr ⟨X, h⟩)))
      union_sub := fun u X h x hx ↦ Or.inl ⟨u, X, h, hx⟩
      inter_sup := fun _ hz _ _ u _ hu ↦ hz hu }
  let build := buildStageSeq σ hdom_ne C D hC_inf hC_sub hC_disj hD_inf hD_sub hD_disj stage0
  have build_mono_succ : ∀ n u X, (build n).toFun u = some X → (build (n + 1)).toFun u = some X :=
    fun n ↦ (Classical.choose_spec (exists_nextStageApprox σ hdom_ne C D hC_inf hC_sub hC_disj
      hD_inf hD_sub hD_disj n (build n))).1
  have build_mono : ∀ {m n : ℕ}, m ≤ n → ∀ u X,
      (build m).toFun u = some X → (build n).toFun u = some X := by
    intro m n hmn
    induction hmn with
    | refl => intro _ _ h; exact h
    | step _ ih => intro u X hu; exact build_mono_succ _ u X (ih u X hu)
  have build_diff : ∀ n u v Xu Xv, (build n).toFun u = some Xu → (build n).toFun v = some Xv →
      ∀ x ∈ (Xu : Set VStar) \ (Xv : Set VStar), ((build (n + 1)).toFun x).isSome :=
    fun n ↦ (Classical.choose_spec (exists_nextStageApprox σ hdom_ne C D hC_inf hC_sub hC_disj
      hD_inf hD_sub hD_disj n (build n))).2.1
  have build_edit : ∀ n u Xu (A B : Finset VStar),
      (build n).toFun u = some Xu →
      (∀ a ∈ A, ((build n).toFun a).isSome) → (∀ b ∈ B, ((build n).toFun b).isSome) →
      ∃ v Xv, (build (n + 1)).toFun v = some Xv ∧
        (Xv : Set VStar) = ((Xu : Set VStar) \ (A : Set VStar)) ∪ (B : Set VStar) :=
    fun n ↦ (Classical.choose_spec (exists_nextStageApprox σ hdom_ne C D hC_inf hC_sub hC_disj
      hD_inf hD_sub hD_disj n (build n))).2.2
  let toFun : VStar → Option XFamily := fun u ↦
    if hu : ∃ n : ℕ, ((build n).toFun u).isSome then (build (Nat.find hu)).toFun u else none
  have toFun_iff : ∀ u X, toFun u = some X ↔ ∃ n : ℕ, (build n).toFun u = some X := by
    intro u X
    constructor
    · intro hu
      dsimp only [toFun] at hu
      split_ifs at hu with hex
      exact ⟨Nat.find hex, hu⟩
    · rintro ⟨n, hn⟩
      have hex : ∃ m : ℕ, ((build m).toFun u).isSome := ⟨n, by simp [hn]⟩
      have hmin : Nat.find hex ≤ n := Nat.find_min' hex (by simp [hn])
      obtain ⟨Y, hY⟩ := Option.isSome_iff_exists.mp (Nat.find_spec hex)
      have hY' := build_mono hmin u Y hY
      rw [hY', Option.some.injEq] at hn
      have hsome : toFun u = (build (Nat.find hex)).toFun u := by simp [toFun, hex]
      rw [hsome, hY, hn]
  let τ : ForcingCond :=
    { toFun := toFun
      injOn_dom := by
        intro u₁ u₂ X h₁ h₂
        obtain ⟨m, hm⟩ := (toFun_iff u₁ X).mp h₁
        obtain ⟨n, hn⟩ := (toFun_iff u₂ X).mp h₂
        exact (build (max m n)).injOn_dom
          (build_mono (le_max_left m n) u₁ X hm)
          (build_mono (le_max_right m n) u₂ X hn)
      self_mem := by
        intro u X hu
        obtain ⟨n, hn⟩ := (toFun_iff u X).mp hu
        exact (build n).self_mem hn
      infinite_inter_diff_dom := by
        have hsub : remC ⊆
            {x : VStar | ∀ ⦃u : VStar⦄ ⦃X : XFamily⦄, toFun u = some X → x ∈ (X : Set VStar)} \
              {u : VStar | (toFun u).isSome} := by
          intro z hz
          have hz_inter : z ∈ σ.interImages := (hremC_sub hz).1
          have hz_ndom : z ∉ σ.dom := (hremC_sub hz).2
          have hz_nC : ∀ i : ℕ, z ∉ C i := fun i hzi ↦
            Set.disjoint_left.mp (hC_disj_rem i) hzi hz
          refine ⟨fun u X hu ↦ ?_, fun hsome ↦ ?_⟩
          · obtain ⟨n, hn⟩ := (toFun_iff u X).mp hu
            exact (build n).inter_sup hz_inter hz_ndom (fun i _ ↦ hz_nC i) hn
          · obtain ⟨X, hX⟩ := Option.isSome_iff_exists.mp hsome
            obtain ⟨n, hn⟩ := (toFun_iff z X).mp hX
            rcases (build n).dom_sub hn with ((h | h) | h) | h
            · exact hz_ndom h
            · exact Set.disjoint_left.mp hE_disj_inter h hz_inter
            · rcases Set.mem_iUnion₂.mp h with ⟨i, _, hzi⟩
              exact hz_nC i hzi
            · rcases Set.mem_iUnion₂.mp h with ⟨j, _, hzj⟩
              exact (hD_sub j hzj) (σ.interImages_subset_unionImages hdom_ne hz_inter)
        exact hremC_inf.mono hsub
      infinite_compl_union := by
        have hsub : remD ⊆
            ({x : VStar | ∃ (u : VStar) (X : XFamily),
              toFun u = some X ∧ x ∈ (X : Set VStar)}ᶜ) := by
          rintro z hz ⟨u, X, hu, hzX⟩
          obtain ⟨n, hn⟩ := (toFun_iff u X).mp hu
          rcases (build n).union_sub hn hzX with h | h
          · exact (hremD_sub hz) h
          · rcases Set.mem_iUnion₂.mp h with ⟨i, _, hzi⟩
            exact Set.disjoint_left.mp (hD_disj_rem i) hzi hz
        exact hremD_inf.mono hsub }
  have hle : τ ≤ σ := fun u X hσ ↦ (toFun_iff u X).mpr ⟨0, stage0.ext_sigma hσ⟩
  refine ⟨τ, ForcingCond.dom_mono hle hy, hle, fun xs hxs ↦ ?_⟩
  have hΔ_sub : DeltaList τ xs ⊆ τ.dom := by
    refine delta_subset_of_closed (fun x hx ↦ hxs x hx) ?_ ?_
    · intro u v x Xu Xv _ _ hτu hτv hx
      obtain ⟨m, hm⟩ := (toFun_iff u Xu).mp hτu
      obtain ⟨n, hn⟩ := (toFun_iff v Xv).mp hτv
      obtain ⟨Xx, hXx⟩ := Option.isSome_iff_exists.mp (build_diff (max m n) u v Xu Xv
        (build_mono (le_max_left m n) u Xu hm) (build_mono (le_max_right m n) v Xv hn) x hx)
      exact ForcingCond.mem_dom_iff.mpr ⟨Xx, (toFun_iff x Xx).mpr ⟨max m n + 1, hXx⟩⟩
    · intro u v Xu Xv A B _ hτu hτv _ _ _
      exact ForcingCond.mem_dom_iff.mpr ⟨Xv, hτv⟩
  refine ⟨hΔ_sub, fun u Xu A B hu hτu hA hB ↦ ?_⟩
  obtain ⟨m, hm⟩ := (toFun_iff u Xu).mp hτu
  have hex_finset : ∀ (F : Finset VStar), (F : Set VStar) ⊆ τ.dom →
      ∃ N : ℕ, ∀ a ∈ F, ((build N).toFun a).isSome := by
    intro F hF
    induction F using Finset.induction_on with
    | empty => exact ⟨0, fun a ha ↦ by simp at ha⟩
    | @insert a F ha ih =>
      obtain ⟨N₁, hN₁⟩ := ih fun z hz ↦ hF (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hz))
      obtain ⟨Xa, hXa⟩ := ForcingCond.mem_dom_iff.mp
        (hF (Finset.mem_coe.mpr (Finset.mem_insert_self a F)))
      obtain ⟨N₂, hN₂⟩ := (toFun_iff a Xa).mp hXa
      refine ⟨max N₁ N₂, fun b hb ↦ ?_⟩
      rcases Finset.mem_insert.mp hb with rfl | hbF
      · rw [build_mono (le_max_right N₁ N₂) b Xa hN₂]; rfl
      · obtain ⟨Xb, hXb⟩ := Option.isSome_iff_exists.mp (hN₁ b hbF)
        rw [build_mono (le_max_left N₁ N₂) b Xb hXb]; rfl
  obtain ⟨N₁, hN₁⟩ := hex_finset A (hA.trans hΔ_sub)
  obtain ⟨N₂, hN₂⟩ := hex_finset B (hB.trans hΔ_sub)
  let N := max m (max N₁ N₂)
  obtain ⟨v, Xv, hvN, heq⟩ := build_edit N u Xu A B
    (build_mono (le_max_left m _) u Xu hm)
    (fun a ha ↦ by
      obtain ⟨Xa, hXa⟩ := Option.isSome_iff_exists.mp (hN₁ a ha)
      rw [build_mono ((le_max_left N₁ N₂).trans (le_max_right m _)) a Xa hXa]; rfl)
    (fun b hb ↦ by
      obtain ⟨Xb, hXb⟩ := Option.isSome_iff_exists.mp (hN₂ b hb)
      rw [build_mono ((le_max_right N₁ N₂).trans (le_max_right m _)) b Xb hXb]; rfl)
  have hτv : τ.toFun v = some Xv := (toFun_iff v Xv).mpr ⟨N + 1, hvN⟩
  exact ⟨v, mem_delta_of_mod A B hu hτu hτv hA hB heq, Xv, hτv, heq⟩

/-- Every condition `σ : ForcingCond` and `y : VStar` admit an extension `τ ≤ σ` with `y ∈ τ.dom`
such that every finite list in `τ.dom` is `Good1 τ` (`Lemma ZerothLemmaGood`). -/
theorem zerothLemmaGood (σ : ForcingCond) (y : VStar) :
    ∃ τ : ForcingCond, y ∈ τ.dom ∧ τ ≤ σ ∧
      ∀ xs : List VStar, (∀ x ∈ xs, x ∈ τ.dom) → Good1 τ xs := by
  by_cases hy : y ∈ σ.dom
  · exact zerothLemmaGood_of_mem_dom σ hy
  · obtain ⟨w, hw⟩ := σ.infinite_compl_unionImages.nonempty
    let X₀ : XFamily := insertX y (insertX w xZeroMem)
    have hnot : ∀ v : VStar, σ.toFun v ≠ some X₀ := fun v hv ↦
      hw ⟨v, X₀, hv, by simp [X₀]⟩
    let σ' := σ.extendSingle hy (by simp [X₀]) hnot
    have hle' : σ' ≤ σ := σ.extendSingle_le hy _ hnot
    have hy' : y ∈ σ'.dom := ForcingCond.mem_dom_iff.mpr
      ⟨X₀, σ.extendSingle_apply_self hy _ hnot⟩
    obtain ⟨τ, hyτ, hτle, hgood⟩ := zerothLemmaGood_of_mem_dom σ' hy'
    exact ⟨τ, hyτ, hτle.trans hle', hgood⟩

end ZerothLemmaGood

section ProofStepCounterexamples

/-- Counterexample for `README.md#formalization-notes` (proof of `ZerothLemmaGood`, assumption
`y ∈ dom(σ) ∪ C ∪ D`):
there exist a valid `σ : ForcingCond` and `y : VStar` with `y ∉ σ.dom`, `y ∉ σ.interImages`, and
`y ∈ σ.unionImages`, so `y ∉ σ.dom ∪ C ∪ D` for every `C ⊆ σ.interImages \ σ.dom` and
`D ⊆ σ.unionImagesᶜ`. -/
theorem errata_zerothLemmaGood_y_not_in_dom_union_CD :
    ∃ (σ : ForcingCond) (y : VStar), y ∉ σ.dom ∧
      ∀ (C D : Set VStar), C ⊆ σ.interImages \ σ.dom → D ⊆ σ.unionImagesᶜ →
        y ∉ σ.dom ∪ C ∪ D := by
  classical
  let X₀ : XFamily := insertX (c 0) xZeroMem
  let X₁ : XFamily := insertX (c (-1)) (insertX (c 1) xZeroMem)
  let σ₀ : ForcingCond := (⊤ : ForcingCond).extendSingle
    (u₀ := c 0) (X₀ := X₀) (by simp) (by simp [X₀]) (fun v ↦ by simp)
  have hnot1 : ∀ v : VStar, σ₀.toFun v ≠ some X₁ := by
    intro v hv
    by_cases hv0 : v = c 0
    · subst hv0
      simp only [σ₀, ForcingCond.extendSingle_apply_self, Option.some.injEq] at hv
      have hm : c (-1) ∈ (X₀ : Set VStar) := hv ▸ by simp [X₁]
      simp [X₀] at hm
    · simp only [σ₀, ForcingCond.extendSingle_apply_of_ne _ _ _ _ hv0,
        ForcingCond.top_toFun, reduceCtorEq] at hv
  have hndom1 : c 1 ∉ σ₀.dom := by
    simp [σ₀]
  let σ : ForcingCond := σ₀.extendSingle hndom1 (by simp [X₁]) hnot1
  refine ⟨σ, c (-1), ?_, fun C D hC hD hmem ↦ ?_⟩
  · simp [σ, σ₀]
  · rcases hmem with (hdom | hCin) | hDin
    · simp [σ, σ₀] at hdom
    · have hc0 : σ.toFun (c 0) = some X₀ := by
        have h1 : σ.toFun (c 0) = σ₀.toFun (c 0) :=
          (σ₀.extendSingle_le hndom1 (by simp [X₁]) hnot1)
            ((⊤ : ForcingCond).extendSingle_apply_self (by simp) (by simp [X₀]) _)
        rw [h1]
        exact (⊤ : ForcingCond).extendSingle_apply_self (by simp) (by simp [X₀]) _
      have hm : c (-1) ∈ (X₀ : Set VStar) := (hC hCin).1 hc0
      simp [X₀] at hm
    · have hc1 : σ.toFun (c 1) = some X₁ :=
        σ₀.extendSingle_apply_self hndom1 (by simp [X₁]) hnot1
      exact hD hDin ⟨c 1, X₁, hc1, by simp [X₁]⟩

/-- Counterexample for `README.md#formalization-notes` (proof of `ZerothLemmaGood`, invariant (5)):
for `σ` with `dom(σ) = {c_0}` and `σ(c_0) = X_0`, setting `τ_1(w_X) = X_0 \ {c_0}` yields
`c_0 ∈ σ.interImages` and `c_0 ∉ C` for any `C ⊆ σ.interImages \ σ.dom`, yet `c_0 ∉ X_0 \ {c_0}`
refutes `σ.interImages \ C ⊆ τ_1.interImages`. -/
theorem errata_zerothLemmaGood_inter_without_dom :
    ∃ (σ : ForcingCond) (X : XFamily),
      (∃ (u : VStar) (Xu : XFamily) (A B : Finset VStar),
        σ.toFun u = some Xu ∧ (A : Set VStar) ⊆ σ.dom ∧ (B : Set VStar) ⊆ σ.dom ∧
        X = editX Xu A B) ∧
      ∃ z ∈ σ.interImages, ∀ C : Set VStar, C ⊆ σ.interImages \ σ.dom →
        z ∉ C ∧ z ∉ (X : Set VStar) := by
  let σ : ForcingCond := (⊤ : ForcingCond).extendSingle
    (u₀ := c 0) (X₀ := xZeroMem) (by simp) (by simp) (fun v ↦ by simp)
  let X : XFamily := editX xZeroMem {c 0} ∅
  have hσ_c0 : σ.toFun (c 0) = some xZeroMem :=
    (⊤ : ForcingCond).extendSingle_apply_self (by simp) (by simp) _
  have hσ_ne : ∀ u ≠ c 0, σ.toFun u = none := fun u hu0 ↦
    (⊤ : ForcingCond).extendSingle_apply_of_ne (by simp) (by simp) _ hu0
  refine ⟨σ, X, ⟨c 0, xZeroMem, {c 0}, ∅, hσ_c0, ?_, by simp, rfl⟩, c 0, ?_, fun C hC ↦ ?_⟩
  · intro u hu
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hu
    subst hu
    exact ForcingCond.mem_dom_iff.mpr ⟨xZeroMem, hσ_c0⟩
  · intro u Xu hu
    by_cases hu0 : u = c 0
    · subst hu0
      rw [hσ_c0, Option.some.injEq] at hu
      exact hu ▸ by simp
    · rw [hσ_ne u hu0] at hu
      simp at hu
  · refine ⟨fun hc ↦ ?_, by simp [X]⟩
    exact (hC hc).2 (ForcingCond.mem_dom_iff.mpr ⟨xZeroMem, hσ_c0⟩)

/-- Counterexample for `README.md#formalization-notes` (proof of `ZerothLemmaGood`, base step `τ_0`
when `y ∉ dom(σ)`):
the empty condition `⊤ : ForcingCond` is a valid element of `ℙ` with `c_0 ∉ ⊤.dom`, yet no
`u_y ∈ ⊤.dom` exists. -/
theorem errata_zerothLemmaGood_empty_dom :
    (c 0 ∉ (⊤ : ForcingCond).dom) ∧ ¬ ∃ u : VStar, u ∈ (⊤ : ForcingCond).dom := by
  simp

end ProofStepCounterexamples

end Papers.arxiv_2509_14222
