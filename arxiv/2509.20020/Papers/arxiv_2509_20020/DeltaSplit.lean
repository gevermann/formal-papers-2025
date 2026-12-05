module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurice Wenig, Paul G. Rump, Mark Blacher,
   Joachim Giesen, "The Syntax and Semantics of einsum", arXiv:2509.20020,
   https://arxiv.org/abs/2509.20020. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Defs
public import Papers.arxiv_2509_20020.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Delta Split, Delta Merge, and Delta Switch

This module formalizes the `δ`-split, `δ`-merge, and `δ`-switch operations from Section 6.2
(`sec:nesting:general`) of Maurice Wenig, Paul G. Rump, Mark Blacher, and Joachim Giesen,
*"The Syntax and Semantics of einsum"* (`arXiv:2509.20020`):

- **Definition (Delta split and delta merge)** (`main.tex:706-716`): `IsSymbolSplit`,
  `IsDeltaSplit`, and syntactic validity preservation `IsDeltaSplit.valid`.
- **Theorem (Equivalence of `δ`-split and `δ`-merge)** (`main.tex:723-752`):
  `delta_split_merge_equiv`.
- **Delta switch symmetry** (`main.tex:718-721`): `delta_switch_equiv`.
-/

public section

namespace Papers.arxiv_2509_20020

private theorem forall₂_getElem {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) (k : ℕ) (hk₁ : k < l₁.length) (hk₂ : k < l₂.length) :
    R l₁[k] l₂[k] := by
  induction h generalizing k with
  | nil => simp at hk₁
  | cons hr _ ih =>
    cases k with
    | zero => exact hr
    | succ k' => exact ih k' (Nat.lt_of_succ_lt_succ hk₁) (Nat.lt_of_succ_lt_succ hk₂)

/-! ### Delta Split and Delta Merge (`main.tex:706-752`) -/

/-- Index string `I'` is obtained from `I` by replacing all, some, or none of the occurrences
of `a` with `b` (Definition: Delta split and delta merge, `main.tex:712-713`). -/
public abbrev IsSymbolSplit {σ : Type*} (a b : σ) (I I' : List σ) : Prop :=
  List.Forall₂ (fun x y => y = x ∨ (x = a ∧ y = b)) I I'

/-- Replacing every `b` back with `a` recovers `I` from any `IsSymbolSplit a b I I'`
when `b ∉ I`. -/
theorem IsSymbolSplit.map_merge {σ : Type*} [DecidableEq σ] {a b : σ} {I I' : List σ}
    (h : IsSymbolSplit a b I I') (hb : b ∉ I) :
    I'.map (fun s => if s = b then a else s) = I := by
  induction h with
  | nil => rfl
  | @cons x y xs ys hxy _ ih =>
    have hxb : x ≠ b := fun heq => hb (heq ▸ List.mem_cons_self)
    have hxs : b ∉ xs := fun hm => hb (List.mem_cons_of_mem _ hm)
    simp only [List.map_cons]
    congr 1
    · rcases hxy with rfl | ⟨rfl, rfl⟩
      · simp [hxb]
      · simp
    · exact ih hxs

/-- Every symbol in a split string `I'` is either already in `I` or equal to `b`. -/
theorem IsSymbolSplit.mem_or_eq {σ : Type*} {a b : σ} {I I' : List σ}
    (h : IsSymbolSplit a b I I') {s : σ} (hs : s ∈ I') : s ∈ I ∨ s = b := by
  induction h with
  | nil => simp at hs
  | @cons x y xs ys hxy _ ih =>
    rcases List.mem_cons.mp hs with rfl | hs'
    · rcases hxy with rfl | ⟨rfl, rfl⟩
      · exact Or.inl List.mem_cons_self
      · exact Or.inr rfl
    · rcases ih hs' with hm | rfl
      · exact Or.inl (List.mem_cons_of_mem _ hm)
      · exact Or.inr rfl

/-- Conversely, every symbol of `I` other than `a` still appears in `I'`. -/
theorem IsSymbolSplit.mem_of_mem_ne {σ : Type*} {a b : σ} {I I' : List σ}
    (h : IsSymbolSplit a b I I') {s : σ} (hs : s ∈ I) (hne : s ≠ a) : s ∈ I' := by
  induction h with
  | nil => simp at hs
  | @cons x y xs ys hxy _ ih =>
    rcases List.mem_cons.mp hs with rfl | hs'
    · rcases hxy with rfl | ⟨rfl, rfl⟩
      · exact List.mem_cons_self
      · exact absurd rfl hne
    · exact List.mem_cons_of_mem _ (ih hs')

/-- Relationship defining a `δ`-split from `e` to `e'` (and inversely a `δ`-merge from `e'`
to `e`) (Definition: Delta split and delta merge, `main.tex:706-716`). -/
public structure IsDeltaSplit {σ R : Type*} [DecidableEq σ] [Zero R] [One R]
    (a b : σ) (e e' : EinsumExpr σ R) : Prop where
  /-- The split symbol `a` appears in at least one input string of `e`. -/
  a_mem : a ∈ e.usedSymbols
  /-- The fresh symbol `b` does not appear in any input string of `e`. -/
  b_not_mem : b ∉ e.usedSymbols
  /-- `e'` prepends `([a, b], δ₁)` to a list `inputs'` of split input operands. -/
  inputs_eq : ∃ inputs' : List (List σ × Tensor R),
    e'.inputs = ([a, b], Tensor.unitMatrix (e.axisLen a)) :: inputs' ∧
    List.Forall₂ (fun p q => IsSymbolSplit a b p.1 q.1 ∧ p.2 = q.2) e.inputs inputs'
  /-- The output string of `e'` is a `(a, b)`-split of the output string of `e`. -/
  out_split : IsSymbolSplit a b e.outIdx e'.outIdx

/-- A `δ`-split preserves syntactic validity. -/
theorem IsDeltaSplit.valid {σ R : Type*} [DecidableEq σ] [Zero R] [One R]
    {a b : σ} {e e' : EinsumExpr σ R} (hsp : IsDeltaSplit a b e e') (he : e.Valid) :
    e'.Valid := by
  obtain ⟨inputs', hinputs', hfor⟩ := hsp.inputs_eq
  let d' : σ → ℕ := fun s => if s = b then e.axisLen a else e.axisLen s
  have hab : a ≠ b := fun h => hsp.b_not_mem (h ▸ hsp.a_mem)
  have hd'_split : ∀ {I I' : List σ}, IsSymbolSplit a b I I' → (∀ s ∈ I, s ≠ b) →
      I'.map d' = I.map e.axisLen := by
    intro I I' h hnb
    induction h with
    | nil => rfl
    | @cons x y xs ys hxy _ ih =>
      simp only [List.map_cons]
      congr 1
      · rcases hxy with rfl | ⟨rfl, rfl⟩
        · simp [d', hnb y List.mem_cons_self]
        · simp [d']
      · exact ih fun s hs => hnb s (List.mem_cons_of_mem _ hs)
  refine EinsumExpr.Valid.of_hasAxisLen (d := d') ?_ ?_
  · intro q hq
    rw [hinputs'] at hq
    rcases List.mem_cons.mp hq with rfl | hq'
    · simp [d', hab]
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq'
      have hlen : e.inputs.length = inputs'.length := hfor.length_eq
      have hpair := forall₂_getElem hfor k (hlen ▸ hk) hk
      rw [← hpair.2, he.hasAxisLen_axisLen _ (List.getElem_mem (hlen ▸ hk))]
      exact (hd'_split hpair.1 (fun s hs heqb => hsp.b_not_mem
        (heqb ▸ EinsumExpr.mem_usedSymbols.mpr ⟨_, List.getElem_mem (hlen ▸ hk), hs⟩))).symm
  · intro s hs
    rw [hinputs']
    rcases hsp.out_split.mem_or_eq hs with hs_in | hsb
    · by_cases hsa : s = a
      · rw [hsa]
        exact ⟨([a, b], Tensor.unitMatrix (e.axisLen a)), List.mem_cons_self, by simp⟩
      · obtain ⟨p, hp, hsp_mem⟩ := he.out_subset s hs_in
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
        have hlen : e.inputs.length = inputs'.length := hfor.length_eq
        have hpair := forall₂_getElem hfor k hk (hlen ▸ hk)
        exact ⟨inputs'[k]'(hlen ▸ hk), List.mem_cons_of_mem _ (List.getElem_mem _),
          hpair.1.mem_of_mem_ne hsp_mem hsa⟩
    · rw [hsb]
      exact ⟨([a, b], Tensor.unitMatrix (e.axisLen a)), List.mem_cons_self, by simp⟩

/-- **Theorem (Equivalence of `δ`-split and `δ`-merge)** (`main.tex:723-752`):
Applying a `δ`-split (or inversely a `δ`-merge) yields a semantically equivalent `einsum`
expression. -/
theorem delta_split_merge_equiv {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    {a b : σ} {e e' : EinsumExpr σ R} (hsp : IsDeltaSplit a b e e') (he : e.Valid) :
    e'.eval (hsp.valid he) = e.eval he := by
  obtain ⟨inputs', hinputs', hfor⟩ := hsp.inputs_eq
  have he' : e'.Valid := hsp.valid he
  have hab : a ≠ b := fun h => hsp.b_not_mem (h ▸ hsp.a_mem)
  let d' : σ → ℕ := fun s => if s = b then e.axisLen a else e.axisLen s
  have hd'_on_e : ∀ s ∈ e.usedSymbols, d' s = e.axisLen s := by
    intro s hs
    have hne : s ≠ b := fun h => hsp.b_not_mem (h ▸ hs)
    simp [d', hne]
  have hd'_split : ∀ {I I' : List σ}, IsSymbolSplit a b I I' → (∀ s ∈ I, s ≠ b) →
      I'.map d' = I.map e.axisLen := by
    intro I I' h hnb
    induction h with
    | nil => rfl
    | @cons x y xs ys hxy _ ih =>
      simp only [List.map_cons]
      congr 1
      · rcases hxy with rfl | ⟨rfl, rfl⟩
        · simp [d', hnb y List.mem_cons_self]
        · simp [d']
      · exact ih fun s hs => hnb s (List.mem_cons_of_mem _ hs)
  have hd' : HasAxisLen e'.inputs d' := by
    intro q hq
    rw [hinputs'] at hq
    rcases List.mem_cons.mp hq with rfl | hq'
    · simp [d', hab]
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq'
      have hlen : e.inputs.length = inputs'.length := hfor.length_eq
      have hpair := forall₂_getElem hfor k (hlen ▸ hk) hk
      rw [← hpair.2, he.hasAxisLen_axisLen _ (List.getElem_mem (hlen ▸ hk))]
      exact (hd'_split hpair.1 (fun s hs heqb => hsp.b_not_mem
        (heqb ▸ EinsumExpr.mem_usedSymbols.mpr ⟨_, List.getElem_mem (hlen ▸ hk), hs⟩))).symm
  have hS' : e'.usedSymbols = insert b e.usedSymbols := by
    ext s
    rw [EinsumExpr.mem_usedSymbols, Finset.mem_insert, EinsumExpr.mem_usedSymbols, hinputs']
    constructor
    · rintro ⟨q, hq, hsq⟩
      rcases List.mem_cons.mp hq with rfl | hq'
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsq
        rcases hsq with rfl | rfl
        · exact Or.inr (EinsumExpr.mem_usedSymbols.mp hsp.a_mem)
        · exact Or.inl rfl
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq'
        have hlen : e.inputs.length = inputs'.length := hfor.length_eq
        have hpair := forall₂_getElem hfor k (hlen ▸ hk) hk
        rcases hpair.1.mem_or_eq hsq with hs_in | rfl
        · exact Or.inr ⟨_, List.getElem_mem (hlen ▸ hk), hs_in⟩
        · exact Or.inl rfl
    · rintro (hsb | ⟨p, hp, hsp_mem⟩)
      · rw [hsb]
        exact ⟨([a, b], Tensor.unitMatrix (e.axisLen a)), List.mem_cons_self, by simp⟩
      · by_cases hsa : s = a
        · rw [hsa]
          exact ⟨([a, b], Tensor.unitMatrix (e.axisLen a)), List.mem_cons_self, by simp⟩
        · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
          have hlen : e.inputs.length = inputs'.length := hfor.length_eq
          have hpair := forall₂_getElem hfor k hk (hlen ▸ hk)
          exact ⟨inputs'[k]'(hlen ▸ hk), List.mem_cons_of_mem _ (List.getElem_mem _),
            hpair.1.mem_of_mem_ne hsp_mem hsa⟩
  have hshape : e'.outIdx.map d' = e.outIdx.map e.axisLen :=
    hd'_split hsp.out_split fun s hs heqb =>
      hsp.b_not_mem (heqb ▸ he.out_subset_usedSymbols s hs)
  rw [e'.eval_eq_evalWith he' hd']
  refine Tensor.ext hshape fun x y hxy => ?_
  let x₀ : Pos (e'.outIdx.map d') := x
  let y₀ : Pos (e.outIdx.map e.axisLen) := y
  change (∑ xf ∈ Finset.univ.filter (fun xf : GlobalPos e'.usedSymbols d' =>
        proj xf e'.outIdx he'.out_subset_usedSymbols = x₀), _) =
      ∑ xe ∈ Finset.univ.filter (fun xe : GlobalPos e.usedSymbols e.axisLen =>
        proj xe e.outIdx he.out_subset_usedSymbols = y₀), _
  have ha' : a ∈ e'.usedSymbols := by rw [hS']; exact Finset.mem_insert_of_mem hsp.a_mem
  have hb' : b ∈ e'.usedSymbols := by rw [hS']; exact Finset.mem_insert_self b _
  -- Step 1: Drop all terms where `xf a ≠ xf b` since `δ₁(xf a, xf b) = 0`.
  have hfilter :
      (∑ xf ∈ Finset.univ.filter (fun xf : GlobalPos e'.usedSymbols d' =>
          proj xf e'.outIdx he'.out_subset_usedSymbols = x₀),
        ∏ i : Fin e'.inputs.length,
          (e'.inputs[i]).2.entry
            (Pos.cast (hd' _ (List.getElem_mem i.2)).symm
              (proj xf (e'.inputs[i]).1 (fun _ hs => e'.mem_usedSymbols_of_getElem i hs)))) =
      ∑ xf ∈ (Finset.univ.filter (fun xf : GlobalPos e'.usedSymbols d' =>
          proj xf e'.outIdx he'.out_subset_usedSymbols = x₀)).filter
          (fun xf => (xf ⟨a, ha'⟩ : ℕ) = (xf ⟨b, hb'⟩ : ℕ)),
        ∏ i : Fin e'.inputs.length,
          (e'.inputs[i]).2.entry
            (Pos.cast (hd' _ (List.getElem_mem i.2)).symm
              (proj xf (e'.inputs[i]).1 (fun _ hs => e'.mem_usedSymbols_of_getElem i hs))) := by
    symm
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun xf _ => ?_
    by_cases heq : (xf ⟨a, ha'⟩ : ℕ) = (xf ⟨b, hb'⟩ : ℕ)
    · simp only [heq, ↓reduceIte]
    · simp only [heq, ↓reduceIte]
      symm
      have hlen' : e'.inputs.length = inputs'.length + 1 := by simp [hinputs']
      rw [Fintype.prod_equiv (finCongr hlen') _ (fun i : Fin (inputs'.length + 1) =>
        (e'.inputs[(finCongr hlen').symm i]).2.entry
          (Pos.cast (hd' _ (List.getElem_mem ((finCongr hlen').symm i).2)).symm
            (proj xf (e'.inputs[(finCongr hlen').symm i]).1
              (fun _ hs => e'.mem_usedSymbols_of_getElem ((finCongr hlen').symm i) hs))))
        (fun i => Tensor.entry_congr (by simp)
          (fun k _ _ => by
            simp only [Pos.cast_val, proj_val]; exact GlobalPos.val_congr xf (by simp)))]
      rw [Fin.prod_univ_succ]
      have h0pair : e'.inputs[(finCongr hlen').symm 0] =
          ([a, b], Tensor.unitMatrix (e.axisLen a)) := by
        change e'.inputs[0]'(by simp [hinputs']) = _
        simp [hinputs']
      have h0zero :
          (e'.inputs[(finCongr hlen').symm 0]).2.entry
            (Pos.cast (hd' _ (List.getElem_mem ((finCongr hlen').symm 0).2)).symm
              (proj xf (e'.inputs[(finCongr hlen').symm 0]).1
                (fun _ hs => e'.mem_usedSymbols_of_getElem ((finCongr hlen').symm 0) hs))) = 0 := by
        have hT0 : (e'.inputs[(finCongr hlen').symm 0]).2 =
            Tensor.unitMatrix (R := R) (e.axisLen a) := congrArg Prod.snd h0pair
        let p0 : Pos (Tensor.unitMatrix (R := R) (e.axisLen a)).shape :=
          Pos.cast (congrArg Tensor.shape hT0)
            (Pos.cast (hd' _ (List.getElem_mem ((finCongr hlen').symm 0).2)).symm
              (proj xf (e'.inputs[(finCongr hlen').symm 0]).1
                (fun _ hs => e'.mem_usedSymbols_of_getElem ((finCongr hlen').symm 0) hs)))
        have hent : (e'.inputs[(finCongr hlen').symm 0]).2.entry
            (Pos.cast (hd' _ (List.getElem_mem ((finCongr hlen').symm 0).2)).symm
              (proj xf (e'.inputs[(finCongr hlen').symm 0]).1
                (fun _ hs => e'.mem_usedSymbols_of_getElem ((finCongr hlen').symm 0) hs))) =
            (Tensor.unitMatrix (R := R) (e.axisLen a)).entry p0 :=
          Tensor.entry_congr hT0 fun k _ _ => by simp only [p0, Pos.cast_val]
        let p0' : Pos [e.axisLen a, e.axisLen a] := p0
        rw [hent]
        change (Tensor.unitMatrix (R := R) (e.axisLen a)).entry p0' = 0
        rw [Tensor.unitMatrix_entry]
        have hI0 : (e'.inputs[(finCongr hlen').symm 0]).1 = [a, b] := congrArg Prod.fst h0pair
        have hv0 : (p0' ⟨0, by simp⟩ : ℕ) = (xf ⟨a, ha'⟩ : ℕ) :=
          GlobalPos.val_congr xf (by simp only [hI0]; rfl)
        have hv1 : (p0' ⟨1, by simp⟩ : ℕ) = (xf ⟨b, hb'⟩ : ℕ) :=
          GlobalPos.val_congr xf (by simp only [hI0]; rfl)
        rw [hv0, hv1]
        simp [heq]
      rw [h0zero, zero_mul]
  rw [hfilter]
  -- Step 2: Biject global positions `xf` satisfying `xf a = xf b` with `xe ∈ GlobalPos S_e`.
  have hsplit_val : ∀ (xf : GlobalPos e'.usedSymbols d')
      (heqab : (xf ⟨a, ha'⟩ : ℕ) = (xf ⟨b, hb'⟩ : ℕ))
      {I I' : List σ} (hspI : IsSymbolSplit a b I I')
      (hI : ∀ s ∈ I, s ∈ e.usedSymbols) (hI' : ∀ s ∈ I', s ∈ e'.usedSymbols)
      (k : ℕ) (hk : k < I.length) (hk' : k < I'.length),
      (xf ⟨I'[k]'hk', hI' _ (List.getElem_mem hk')⟩ : ℕ) =
        (xf ⟨I[k]'hk, by rw [hS']; exact Finset.mem_insert_of_mem (hI _ (List.getElem_mem hk))⟩ :
          ℕ) := by
    intro xf heqab I I' hspI hI hI' k hk hk'
    have hrel := forall₂_getElem hspI k hk hk'
    rcases hrel with heqs | ⟨hxa, hyb⟩
    · exact GlobalPos.val_congr xf heqs
    · exact (GlobalPos.val_congr xf hyb).trans
        (heqab.symm.trans (GlobalPos.val_congr xf hxa.symm))
  refine Finset.sum_bij
    (fun (xf : GlobalPos e'.usedSymbols d') _ =>
      fun s : e.usedSymbols =>
        Fin.cast (hd'_on_e s.1 s.2)
          (xf ⟨s.1, (by rw [hS']; exact Finset.mem_insert_of_mem s.2)⟩))
    ?_ ?_ ?_ ?_
  · intro xf hxf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxf ⊢
    rcases hxf with ⟨hproj, heqab⟩
    apply Pos.eq_of_val_eq
    intro k
    have hk₁ : k.1 < (e'.outIdx.map d').length := by rw [hshape]; exact k.2
    have h1 := congrArg (fun p : Pos (e'.outIdx.map d') => (p ⟨k.1, hk₁⟩ : ℕ)) hproj
    simp only [proj_val, Fin.val_cast] at h1 ⊢
    have hkI : k.1 < e.outIdx.length := by simpa only [List.length_map] using k.2
    have hkI' : k.1 < e'.outIdx.length := by rw [← hsp.out_split.length_eq]; exact hkI
    have hstep := hsplit_val xf heqab hsp.out_split he.out_subset_usedSymbols
      he'.out_subset_usedSymbols k.1 hkI hkI'
    exact hstep.symm.trans (h1.trans (hxy k.1 hk₁ k.2))
  · intro x₁ hx₁ x₂ hx₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    funext s
    have hm : s.1 = b ∨ s.1 ∈ e.usedSymbols := by
      rw [← Finset.mem_insert, ← hS']; exact s.2
    rcases hm with hsb | hse
    · have ha_eq := congrArg Fin.val (congrFun h ⟨a, hsp.a_mem⟩)
      simp only [Fin.val_cast] at ha_eq
      exact Fin.ext ((GlobalPos.val_congr x₁ hsb).trans
        (hx₁.2.symm.trans (ha_eq.trans (hx₂.2.trans (GlobalPos.val_congr x₂ hsb.symm)))))
    · have hs_eq := congrArg Fin.val (congrFun h ⟨s.1, hse⟩)
      simp only [Fin.val_cast] at hs_eq
      exact Fin.ext ((GlobalPos.val_congr x₁ rfl).trans
        (hs_eq.trans (GlobalPos.val_congr x₂ rfl)))
  · intro xe hxe
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxe
    let xf : GlobalPos e'.usedSymbols d' := fun s =>
      if h : s.1 = b then
        Fin.cast (by simp [d', h]) (xe ⟨a, hsp.a_mem⟩)
      else
        have hse : s.1 ∈ e.usedSymbols := by
          have hm : s.1 ∈ insert b e.usedSymbols := by rw [← hS']; exact s.2
          rcases Finset.mem_insert.mp hm with heqb | hmem
          · exact absurd heqb h
          · exact hmem
        Fin.cast (hd'_on_e s.1 hse).symm (xe ⟨s.1, hse⟩)
    have hxf_ab : (xf ⟨a, ha'⟩ : ℕ) = (xf ⟨b, hb'⟩ : ℕ) := by
      simp [xf, hab]
    refine ⟨xf, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, hxf_ab⟩
      apply Pos.eq_of_val_eq
      intro k
      have hk₂ : k.1 < (e.outIdx.map e.axisLen).length := by rw [← hshape]; exact k.2
      have hkI : k.1 < e.outIdx.length := by simpa only [List.length_map] using hk₂
      have hkI' : k.1 < e'.outIdx.length := by rw [← hsp.out_split.length_eq]; exact hkI
      have h2 := congrArg (fun p : Pos (e.outIdx.map e.axisLen) => (p ⟨k.1, hk₂⟩ : ℕ)) hxe
      simp only [proj_val] at h2 ⊢
      have hstep := hsplit_val xf hxf_ab hsp.out_split he.out_subset_usedSymbols
        he'.out_subset_usedSymbols k.1 hkI hkI'
      have hnb : e.outIdx[k.1] ≠ b := fun heqb =>
        hsp.b_not_mem (heqb ▸ he.out_subset_usedSymbols _ (List.getElem_mem hkI))
      have hmem' : e.outIdx[k.1] ∈ e'.usedSymbols := by
        rw [hS']
        exact Finset.mem_insert_of_mem (he.out_subset_usedSymbols _ (List.getElem_mem hkI))
      have hxf_e : (xf ⟨e.outIdx[k.1], hmem'⟩ : ℕ) =
          (xe ⟨e.outIdx[k.1], he.out_subset_usedSymbols _ (List.getElem_mem hkI)⟩ : ℕ) := by
        simp [xf, hnb]
      exact hstep.trans (hxf_e.trans (h2.trans (hxy k.1 k.2 hk₂).symm))
    · funext s
      have hnb : s.1 ≠ b := fun h => hsp.b_not_mem (h ▸ s.2)
      exact Fin.ext (by simp [xf, hnb])
  · intro xf hxf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxf
    have hlen' : e'.inputs.length = inputs'.length + 1 := by simp [hinputs']
    rw [Fintype.prod_equiv (finCongr hlen') _ (fun i : Fin (inputs'.length + 1) =>
      (e'.inputs[(finCongr hlen').symm i]).2.entry
        (Pos.cast (hd' _ (List.getElem_mem ((finCongr hlen').symm i).2)).symm
          (proj xf (e'.inputs[(finCongr hlen').symm i]).1
            (fun _ hs => e'.mem_usedSymbols_of_getElem ((finCongr hlen').symm i) hs))))
      (fun i => Tensor.entry_congr (by simp)
        (fun k _ _ => by
          simp only [Pos.cast_val, proj_val]; exact GlobalPos.val_congr xf (by simp)))]
    rw [Fin.prod_univ_succ]
    have h0pair : e'.inputs[(finCongr hlen').symm 0] =
        ([a, b], Tensor.unitMatrix (e.axisLen a)) := by
      change e'.inputs[0]'(by simp [hinputs']) = _
      simp [hinputs']
    have h0one :
        (e'.inputs[(finCongr hlen').symm 0]).2.entry
          (Pos.cast (hd' _ (List.getElem_mem ((finCongr hlen').symm 0).2)).symm
            (proj xf (e'.inputs[(finCongr hlen').symm 0]).1
              (fun _ hs => e'.mem_usedSymbols_of_getElem ((finCongr hlen').symm 0) hs))) = 1 := by
      have hT0 : (e'.inputs[(finCongr hlen').symm 0]).2 =
          Tensor.unitMatrix (R := R) (e.axisLen a) := congrArg Prod.snd h0pair
      let p0 : Pos (Tensor.unitMatrix (R := R) (e.axisLen a)).shape :=
        Pos.cast (congrArg Tensor.shape hT0)
          (Pos.cast (hd' _ (List.getElem_mem ((finCongr hlen').symm 0).2)).symm
            (proj xf (e'.inputs[(finCongr hlen').symm 0]).1
              (fun _ hs => e'.mem_usedSymbols_of_getElem ((finCongr hlen').symm 0) hs)))
      have hent : (e'.inputs[(finCongr hlen').symm 0]).2.entry
          (Pos.cast (hd' _ (List.getElem_mem ((finCongr hlen').symm 0).2)).symm
            (proj xf (e'.inputs[(finCongr hlen').symm 0]).1
              (fun _ hs => e'.mem_usedSymbols_of_getElem ((finCongr hlen').symm 0) hs))) =
          (Tensor.unitMatrix (R := R) (e.axisLen a)).entry p0 :=
        Tensor.entry_congr hT0 fun k _ _ => by simp only [p0, Pos.cast_val]
      let p0' : Pos [e.axisLen a, e.axisLen a] := p0
      rw [hent]
      change (Tensor.unitMatrix (R := R) (e.axisLen a)).entry p0' = 1
      rw [Tensor.unitMatrix_entry]
      have hI0 : (e'.inputs[(finCongr hlen').symm 0]).1 = [a, b] := congrArg Prod.fst h0pair
      have hv0 : (p0' ⟨0, by simp⟩ : ℕ) = (xf ⟨a, ha'⟩ : ℕ) :=
        GlobalPos.val_congr xf (by simp only [hI0]; rfl)
      have hv1 : (p0' ⟨1, by simp⟩ : ℕ) = (xf ⟨b, hb'⟩ : ℕ) :=
        GlobalPos.val_congr xf (by simp only [hI0]; rfl)
      rw [hv0, hv1, hxf.2]
      simp
    rw [h0one, one_mul]
    refine Fintype.prod_equiv (finCongr hfor.length_eq.symm) _ _ fun i => ?_
    have hi_e : i.1 < e.inputs.length := hfor.length_eq.symm ▸ i.2
    have hpair_e' : e'.inputs[(finCongr hlen').symm i.succ] = inputs'[i] := by
      change e'.inputs[i.1 + 1]'(by simp [hinputs']) = _
      simp [hinputs']
    have hrel := forall₂_getElem hfor i.1 hi_e i.2
    have hTeq : (e'.inputs[(finCongr hlen').symm i.succ]).2 =
        (e.inputs[finCongr hfor.length_eq.symm i]).2 := by
      rw [hpair_e']
      exact hrel.2.symm
    apply Tensor.entry_congr hTeq
    intro k hk₁ hk₂
    simp only [Pos.cast_val, proj_val, Fin.val_cast]
    have hIeq : (e'.inputs[(finCongr hlen').symm i.succ]).1 = (inputs'[i]).1 :=
      congrArg Prod.fst hpair_e'
    have hk_e : k < (e.inputs[i.1]'hi_e).1.length := by
      have := he.lengths_match _ (List.getElem_mem hi_e)
      change (e.inputs[i.1]'hi_e).1.length = (e.inputs[i.1]'hi_e).2.shape.length at this
      have hshape_eq : (e.inputs[finCongr hfor.length_eq.symm i]).2.shape.length =
          (e.inputs[i.1]'hi_e).2.shape.length := rfl
      omega
    have hk_i' : k < (inputs'[i]).1.length := hrel.1.length_eq ▸ hk_e
    have hk_e' : k < (e'.inputs[(finCongr hlen').symm i.succ]).1.length := by
      rw [hIeq]; exact hk_i'
    have hsym1 :
        (e'.inputs[(finCongr hlen').symm i.succ]).1[k]'hk_e' = (inputs'[i]).1[k]'hk_i' := by
      simp only [hIeq]
    exact (GlobalPos.val_congr xf hsym1).trans
      (hsplit_val xf hxf.2 hrel.1
        (fun _ hs => e.mem_usedSymbols_of_getElem ⟨i.1, hi_e⟩ hs)
        (fun _ hs => by
          have : (inputs'[i]).1 = (e'.inputs[(finCongr hlen').symm i.succ]).1 := hIeq.symm
          exact e'.mem_usedSymbols_of_getElem ((finCongr hlen').symm i.succ) (this ▸ hs))
        k hk_e hk_i')

/-- **Delta switch symmetry** (`main.tex:718-721`):
Because `δ₁` is symmetric, swapping its two index symbols `a` and `b` in an `einsum` expression
leaves the semantic value unchanged. -/
theorem delta_switch_equiv {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    (a b : σ) (n : ℕ) (rest : List (List σ × Tensor R)) (I : List σ)
    (h₁ : (EinsumExpr.mk (([a, b], Tensor.unitMatrix n) :: rest) I).Valid)
    (h₂ : (EinsumExpr.mk (([b, a], Tensor.unitMatrix n) :: rest) I).Valid) :
    (EinsumExpr.mk (([a, b], Tensor.unitMatrix n) :: rest) I).eval h₁ =
      (EinsumExpr.mk (([b, a], Tensor.unitMatrix n) :: rest) I).eval h₂ := by
  classical
  let e₁ : EinsumExpr σ R := ⟨([a, b], Tensor.unitMatrix n) :: rest, I⟩
  let e₂ : EinsumExpr σ R := ⟨([b, a], Tensor.unitMatrix n) :: rest, I⟩
  have hS : e₂.usedSymbols = e₁.usedSymbols := by
    ext s
    simp only [EinsumExpr.mem_usedSymbols, e₁, e₂, List.mem_cons, exists_eq_or_imp,
      List.not_mem_nil, or_false]
    tauto
  have hd₂ : HasAxisLen e₂.inputs e₁.axisLen := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · have h1ab := h₁.hasAxisLen_axisLen ([a, b], Tensor.unitMatrix n) List.mem_cons_self
      simp only [Tensor.unitMatrix_shape, List.map_cons, List.map_nil, List.cons.injEq,
        and_true] at h1ab ⊢
      exact ⟨h1ab.2, h1ab.1⟩
    · exact h₁.hasAxisLen_axisLen p (List.mem_cons_of_mem _ hp')
  rw [e₂.eval_eq_evalWith h₂ hd₂]
  refine Tensor.ext (by rfl) fun x y hxy => ?_
  let x₀ : Pos (I.map e₁.axisLen) := x
  let y₀ : Pos (I.map e₁.axisLen) := y
  have hxy_eq : x₀ = y₀ := Pos.eq_of_val_eq fun k => hxy k.1 k.2 k.2
  change (∑ xhat ∈ Finset.univ.filter (fun xhat : GlobalPos e₁.usedSymbols e₁.axisLen =>
        proj xhat I h₁.out_subset_usedSymbols = x₀), (_ : R)) =
      ∑ yhat ∈ Finset.univ.filter (fun yhat : GlobalPos e₂.usedSymbols e₁.axisLen =>
        proj yhat I h₂.out_subset_usedSymbols = y₀), (_ : R)
  rw [← hxy_eq]
  refine Finset.sum_bij
    (fun xhat _ => fun s : e₂.usedSymbols => xhat ⟨s.1, (by rw [← hS]; exact s.2)⟩) ?_ ?_ ?_ ?_
  · intro xhat hxhat
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxhat ⊢
    apply Pos.eq_of_val_eq
    intro k
    have h := congrArg (fun p : Pos (I.map e₁.axisLen) => (p k : ℕ)) hxhat
    exact (GlobalPos.val_congr xhat rfl).trans h
  · intro x₁ _ x₂ _ h
    funext s
    have hv := congrArg Fin.val (congrFun h ⟨s.1, by rw [hS]; exact s.2⟩)
    exact Fin.ext ((GlobalPos.val_congr x₁ rfl).trans (hv.trans (GlobalPos.val_congr x₂ rfl)))
  · intro yhat hyhat
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hyhat
    refine ⟨fun s => yhat ⟨s.1, by rw [hS]; exact s.2⟩, ?_,
      funext fun s => Fin.ext (GlobalPos.val_congr yhat rfl)⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply Pos.eq_of_val_eq
    intro k
    have h := congrArg (fun p : Pos (I.map e₁.axisLen) => (p k : ℕ)) hyhat
    exact (GlobalPos.val_congr yhat rfl).trans h
  · intro xhat _
    change ∏ i : Fin (rest.length + 1), _ = ∏ i : Fin (rest.length + 1), _
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    refine congrArg₂ (· * ·) ?_ ?_
    · let p₁ : Pos [n, n] :=
        Pos.cast ((h₁.hasAxisLen_axisLen ([a, b], Tensor.unitMatrix n) List.mem_cons_self).symm)
          (proj xhat [a, b] (fun _ hs => e₁.mem_usedSymbols_of_getElem ⟨0, by simp [e₁]⟩ hs))
      let p₂ : Pos [n, n] :=
        Pos.cast ((hd₂ ([b, a], Tensor.unitMatrix n) List.mem_cons_self).symm)
          (proj (fun s : e₂.usedSymbols => xhat ⟨s.1, by rw [← hS]; exact s.2⟩) [b, a]
            (fun _ hs => e₂.mem_usedSymbols_of_getElem ⟨0, by simp [e₂]⟩ hs))
      change (Tensor.unitMatrix n).entry p₁ = (Tensor.unitMatrix n).entry p₂
      rw [Tensor.unitMatrix_entry, Tensor.unitMatrix_entry]
      have ha₁ : a ∈ e₁.usedSymbols :=
        e₁.mem_usedSymbols_of_getElem ⟨0, by simp [e₁]⟩ (by simp [e₁])
      have hb₁ : b ∈ e₁.usedSymbols :=
        e₁.mem_usedSymbols_of_getElem ⟨0, by simp [e₁]⟩ (by simp [e₁])
      have ha₂ : a ∈ e₁.usedSymbols := by
        rw [← hS]; exact e₂.mem_usedSymbols_of_getElem ⟨0, by simp [e₂]⟩ (by simp [e₂])
      have hb₂ : b ∈ e₁.usedSymbols := by
        rw [← hS]; exact e₂.mem_usedSymbols_of_getElem ⟨0, by simp [e₂]⟩ (by simp [e₂])
      have hv1a : (p₁ ⟨0, by simp⟩ : ℕ) = (xhat ⟨a, ha₁⟩ : ℕ) := GlobalPos.val_congr xhat rfl
      have hv1b : (p₁ ⟨1, by simp⟩ : ℕ) = (xhat ⟨b, hb₁⟩ : ℕ) := GlobalPos.val_congr xhat rfl
      have hv2b : (p₂ ⟨0, by simp⟩ : ℕ) = (xhat ⟨b, hb₂⟩ : ℕ) := GlobalPos.val_congr xhat rfl
      have hv2a : (p₂ ⟨1, by simp⟩ : ℕ) = (xhat ⟨a, ha₂⟩ : ℕ) := GlobalPos.val_congr xhat rfl
      have ha : (xhat ⟨a, ha₁⟩ : ℕ) = (xhat ⟨a, ha₂⟩ : ℕ) := GlobalPos.val_congr xhat rfl
      have hb : (xhat ⟨b, hb₁⟩ : ℕ) = (xhat ⟨b, hb₂⟩ : ℕ) := GlobalPos.val_congr xhat rfl
      rw [hv1a, hv1b, hv2b, hv2a, ha, hb]
      simp [eq_comm]
    · refine Finset.prod_congr rfl fun i _ => ?_
      apply Tensor.entry_congr rfl
      intro k _ _
      simp only [Pos.cast_val, proj_val]
      exact GlobalPos.val_congr xhat rfl

/-- Non-degenerate intended-domain producer for `IsDeltaSplit`: splitting the second occurrence of
`a` in the trace expression `#(a, a → λ; A)` on any `n × n` matrix `A` into a fresh symbol `b ≠ a`
yields a valid `δ`-split `#(a, b, a, b → λ; δ₁, A)`. -/
theorem IsDeltaSplit.trace_split {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    {a b : σ} (hab : a ≠ b) (n : ℕ) (A : Tensor R) (hA : A.shape = [n, n]) :
    IsDeltaSplit a b
      (EinsumExpr.mk [([a, a], A)] [])
      (EinsumExpr.mk [([a, b], Tensor.unitMatrix n), ([a, b], A)] []) := by
  have he : (EinsumExpr.mk [([a, a], A)] []).Valid :=
    EinsumExpr.Valid.of_hasAxisLen (d := fun _ => n) (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact hA) (by simp)
  have hax : (EinsumExpr.mk [([a, a], A)] []).axisLen a = n :=
    hasAxisLen_unique he.hasAxisLen_axisLen (d₂ := fun _ => n)
      (by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp
        exact hA)
      ⟨([a, a], A), List.mem_cons_self, by simp⟩
  refine ⟨?_, ?_, ?_, List.Forall₂.nil⟩
  · exact EinsumExpr.mem_usedSymbols.mpr ⟨([a, a], A), List.mem_cons_self, by simp⟩
  · intro hb
    obtain ⟨p, hp, hbp⟩ := EinsumExpr.mem_usedSymbols.mp hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbp
    rcases hbp with rfl | rfl <;> exact hab rfl
  · refine ⟨[([a, b], A)], ?_, ?_⟩
    · rw [hax]
    · exact List.Forall₂.cons
        ⟨List.Forall₂.cons (Or.inl rfl) (List.Forall₂.cons (Or.inr ⟨rfl, rfl⟩) List.Forall₂.nil),
          rfl⟩
        List.Forall₂.nil

end Papers.arxiv_2509_20020
