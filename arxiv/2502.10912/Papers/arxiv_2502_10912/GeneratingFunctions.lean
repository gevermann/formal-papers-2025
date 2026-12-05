/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Colarusso, Sam Evens, "Orbits on a
   product of two flags and a line and the Bruhat order, I", arXiv:2502.10912,
   https://arxiv.org/abs/2502.10912, DOI: https://doi.org/10.1016/j.jpaa.2025.108100. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10912.StandardForm
public import Papers.arxiv_2502_10912.Models

/-!
# Geometric Orbit Counts, List Partitions, and Exponential Generating Functions

Section 4 of Colarusso--Evens (`arXiv:2502.10912`), connecting orbit quotients
of `borelLineStab`, `topLeftBorel`, and `GL (Fin n) K` on `CompleteFlag K n (Fin n → K)` and
`Projectivization K (Fin n → K)` to `Combinatorics.ListPartition`, `ResidualListPartition`,
`listPartitionWithListOfLength`, and `StrictPartialPerm`, together with complex formal
exponential generating functions, recursions, and numerical tables.

## Main declarations

* `Papers.arxiv_2502_10912.stdFlagLastEquivListPartition`,
  `Papers.arxiv_2502_10912.topLeftBorelOrbitEquivListPartition`,
  `Papers.arxiv_2502_10912.card_topLeftBorelOrbit_eq_card_listPartition`: explicit bijection
  $B_{n-1} \backslash \mathrm{Fl}_n(K^n) \simeq \mathrm{PIL}(n)$.
* `Papers.arxiv_2502_10912.stdFlagEquivResidualListPartition`,
  `Papers.arxiv_2502_10912.stabOrbitEquivResidualListPartition`,
  `Papers.arxiv_2502_10912.stabOrbitEquivWithListOfLength`,
  `Papers.arxiv_2502_10912.stabOrbitCount_eq_residualPILCount`: explicit bijections and
  cardinality formulas for $S_i \backslash \mathrm{Fl}_n(K^n)$.
* `Papers.arxiv_2502_10912.borelFlagProjOrbEquivStrictPartialPerm`,
  `Papers.arxiv_2502_10912.glDiagTripleOrbitEquivStrictPartialPerm`: geometric orbit bijections
  with strictly partial permutations $\mathcal{I}_n$.
* `Papers.arxiv_2502_10912.coeff_egfforSi_geom`, `coeff_bigegf_geom`,
  `stabOrbitCount_succ_eq_mul`, `stabOrbitCount_eq_descFactorial_mul_topLeftBorel`,
  `stabOrbitCount_triangle_rows`, `glDiagTripleOrbitCount_first_six`: geometric EGFs,
  recursions, and tables.

## Source correspondence

Source file: `Sinew.tex` (`arXiv:2502.10912`, Section 4
`\label{s:models}`):

* `\label{r:stdflagpil}`: `stdFlagLastEquivListPartition`, `topLeftBorelOrbitEquivListPartition`.
* `\label{p:countSi}`, `\label{eq:countformula}`:
  `stabOrbitEquivResidualListPartition`, `stabOrbitEquivWithListOfLength`,
  `stabOrbitCount_eq_residualPILCount`.
* `\label{p:egfforSi}`, `\label{eq:egfforSi}`: `coeff_egfforSi_geom`.
* `\label{thm:bigegf}`, `\label{eq:biggenfun}`: `coeff_bigegf_geom`.
* `\label{p:nextone}`, `\label{ex:firstsix}`:
  `stabOrbitCount_succ_eq_mul`, `stabOrbitCount_eq_descFactorial_mul_topLeftBorel`,
  `stabOrbitCount_triangle_rows`, `glDiagTripleOrbitCount_first_six`.
* `\label{p:strictly}`: `borelFlagProjOrbEquivStrictPartialPerm`,
  `glDiagTripleOrbitEquivStrictPartialPerm`.

## Formalization notes

See Note 1 under `## Formalization Notes` in `Papers/arxiv_2502_10912/README.md` regarding the
$i = n$ ($k = 0$) boundary case of Equation `\label{eq:PILwithlist}` in Proposition
`\label{p:countSi}`, repaired uniformly via `ResidualListPartition`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2502_10912

open Matrix Module Module.CompleteFlag Combinatorics

section StandardFlagPairHelpers
private lemma decide_mem_erase_delta {n : ℕ} {i : Fin n} {idx : Fin n → Fin n}
    {isHat : Fin n → Bool} (hbij : Function.Bijective idx)
    (hhat : ∀ k, isHat k = true → idx k < i) (k : Fin n) :
    decide (idx k ∈ (insert i ((Finset.univ.filter fun r ↦ isHat r = true).image idx)).erase i) =
      isHat k := by
  have hiff : idx k ∈ (insert i ((Finset.univ.filter fun r ↦ isHat r = true).image idx)).erase i ↔
      isHat k = true := ⟨fun h ↦ by
    obtain ⟨k', hk', heq⟩ := Finset.mem_image.1
      ((Finset.mem_insert.1 (Finset.mem_of_mem_erase h)).resolve_left (Finset.ne_of_mem_erase h))
    exact hbij.1 heq ▸ (Finset.mem_filter.1 hk').2, fun hk ↦ Finset.mem_erase.2 ⟨(hhat k hk).ne,
      Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨k, Finset.mem_filter.2 ⟨by simp, hk⟩, rfl⟩)⟩⟩
  cases hk : isHat k <;> [exact decide_eq_false (by rw [hiff, hk]; exact Bool.false_ne_true);
    exact decide_eq_true (hiff.2 hk)]
private noncomputable def stdFlagOfPair (K : Type*) [Field K] {n : ℕ} {i : Fin n}
    (idx : Fin n → Fin n) (isHat : Fin n → Bool) (hbij : Function.Bijective idx)
    (hhat : ∀ k, isHat k = true → idx k < i) (hi : ∃ k, idx k = i ∧ isHat k = false)
    (hnohat : ∀ k ℓ, idx k = i → isHat k = false → k < ℓ → isHat ℓ = false)
    (hdec : ∀ ℓ k, ℓ < k → isHat ℓ = true → isHat k = true → idx k < idx ℓ) :
    {F : StandardFlag K i // F.idx = idx ∧ F.isHat = isHat} :=
  let Δ := insert i ((Finset.univ.filter fun k ↦ isHat k = true).image idx)
  have hΔ : Δ.Nonempty := Finset.insert_nonempty i _
  have hmax : Δ.max' hΔ = i := (Finset.max'_eq_iff _ _ _).2 ⟨Finset.mem_insert_self i _,
    fun _ hj ↦ (Finset.mem_insert.1 hj).elim (· ▸ le_rfl) fun hj ↦ by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hj; exact (hhat k (Finset.mem_filter.1 hk).2).le⟩
  let τ := deltaCycle i Δ hΔ hmax; let permIdx := Equiv.ofBijective idx hbij
  have hanti : StrictAntiOn (⇑(τ⁻¹ * permIdx)⁻¹) (Δ : Set (Fin n)) := fun a ha b hb hab ↦ by
    have hbne : b ≠ Δ.min' hΔ := fun h ↦ not_le_of_gt hab (h ▸ Finset.min'_le Δ a ha)
    have hidx (x : Fin n) : idx (permIdx⁻¹ x) = x := permIdx.apply_symm_apply x
    have hhat_of (x : Fin n) (hx : x ∈ Δ) (hxne : x ≠ Δ.min' hΔ) :
        isHat (permIdx⁻¹ (τ x)) = true := by
      rw [← decide_mem_erase_delta hbij hhat, decide_eq_true_iff, hidx]
      exact Finset.mem_erase.2 ⟨(lt_of_lt_of_le (deltaCycle_apply_lt_of_ne_min hx hxne)
        (hmax ▸ Finset.le_max' Δ x hx)).ne, (deltaCycle_apply_mem_iff (hmax := hmax) x).2 hx⟩
    have hkb := hhat_of b hb hbne
    simp only [_root_.mul_inv_rev, inv_inv, Equiv.Perm.coe_mul, Function.comp_apply]
    by_cases hamin : a = Δ.min' hΔ
    · have hka : idx (permIdx⁻¹ (τ a)) = i := (hidx (τ a)).trans (hamin ▸ deltaCycle_apply_min)
      have hkaf : isHat (permIdx⁻¹ (τ a)) = false := Bool.eq_false_iff.2 fun h ↦ (hhat _ h).ne hka
      exact lt_of_not_ge fun hge ↦ hge.eq_or_lt.elim (fun h ↦ Bool.false_ne_true (hkaf.symm.trans
        (h ▸ hkb))) fun h ↦ Bool.false_ne_true ((hnohat _ _ hka hkaf h).symm.trans hkb)
    · have hlt := (hidx (τ a)).symm ▸ (hidx (τ b)).symm ▸
        deltaCycle_strictMono_of_ne_min ha hb hamin hbne hab
      exact lt_of_not_ge fun hge ↦ hge.eq_or_lt.elim (fun h ↦ lt_irrefl _ (h ▸ hlt))
        fun h ↦ lt_asymm hlt (hdec _ _ h (hhat_of a ha hamin) hkb)
  let p : DecoratedPermAt n i := ⟨DecoratedPerm.mk (τ⁻¹ * permIdx) Δ hΔ hanti, hmax⟩
  let F : StandardFlag K i := decoratedPermAtEquivStdFlag K i p
  have hspan (m : Fin (n + 1)) : F.1.subspace m = Submodule.span K
      ((fun k : Fin n ↦ stdOrHatVec K i (idx k) (isHat k)) '' {k : Fin n | k.val < m.val}) := by
    rw [show F.1 = stdFlagOfDecoratedPerm K i p from decoratedPermAtEquivStdFlag_apply K i p,
      stdFlagOfDecoratedPerm_subspace]
    have hperm (k : Fin n) : τ (p.1.perm k) = idx k := by
      change τ ((τ⁻¹ * permIdx) k) = idx k
      rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply, Equiv.ofBijective_apply]
    simp_rw [show deltaCycle i p.1.subset p.1.nonempty p.2 = τ from rfl, hperm]
    exact congrArg _ (Set.image_congr fun k _ ↦ by
      rw [show decide (idx k ∈ p.1.subset.erase i) = isHat k from
        decide_mem_erase_delta hbij hhat k])
  have hu := StandardFlag.idx_isHat_unique F ⟨hhat, hi, hnohat, hdec, hspan⟩
  ⟨F, hu.1.symm, hu.2.symm⟩
private lemma stdFlag_ext_idx_isHat {K : Type*} [Field K] {n : ℕ} {i : Fin n}
    {F₁ F₂ : StandardFlag K i} (hidx : F₁.idx = F₂.idx) (hisHat : F₁.isHat = F₂.isHat) :
    F₁ = F₂ := Subtype.ext (CompleteFlag.ext (funext fun m ↦ by
  rw [F₁.spec.2.2.2.2 m, F₂.spec.2.2.2.2 m, hidx, hisHat]))
end StandardFlagPairHelpers

section RemarkStdFlagPIL
private def splitFlagChunks {α : Type*} : List (α × Bool) → List (List α)
  | [] => [] | (a, true) :: xs => [a] :: splitFlagChunks xs
  | (a, false) :: xs => match splitFlagChunks xs with | [] => [[a]] | c :: cs => (a :: c) :: cs
private def tagHatBlock {α : Type*} : List α → List (α × Bool)
  | [] => [] | [a] => [(a, true)] | a :: x :: xs => (a, false) :: tagHatBlock (x :: xs)
private lemma mem_splitFlagChunks_ne_nil {α : Type*} {xs : List (α × Bool)}
    {c : List α} (hc : c ∈ splitFlagChunks xs) : c ≠ [] := by
  induction xs generalizing c with | nil => simp [splitFlagChunks] at hc | cons p xs ih =>
    rcases p with ⟨a, _ | _⟩
    · dsimp [splitFlagChunks] at hc; split at hc
      · simp only [List.mem_singleton] at hc; subst hc; simp
      · rename_i c₀ _ heq; exact (List.mem_cons.1 hc).elim (· ▸ List.cons_ne_nil a c₀)
          fun h ↦ ih (heq ▸ List.mem_cons_of_mem c₀ h)
    · exact (List.mem_cons.1 hc).elim (· ▸ List.cons_ne_nil a []) ih
private lemma splitFlagChunks_flatten {α : Type*} (xs : List (α × Bool)) :
    (splitFlagChunks xs).flatten = xs.map Prod.fst := by
  have hne (ys : List (α × Bool)) (h : ys ≠ []) : splitFlagChunks ys ≠ [] := by
    cases ys with | nil => exact (h rfl).elim | cons p ys =>
      rcases p with ⟨a, _ | _⟩ <;> simp [splitFlagChunks]; cases splitFlagChunks ys <;> simp
  induction xs with | nil => rfl | cons p xs ih =>
    rcases p with ⟨a, _ | _⟩
    · dsimp [splitFlagChunks]; cases h : splitFlagChunks xs with
      | nil => have : xs = [] := by_contra fun hn ↦ hne xs hn h; subst this; simp
      | cons c cs => have hfl := ih; rw [h] at hfl; simpa [List.flatten] using hfl
    · simp [splitFlagChunks, ih]
private lemma flatMap_tagHatBlock_map_fst {α : Type*} (cs : List (List α)) :
    (cs.flatMap tagHatBlock).map Prod.fst = cs.flatten := by
  have htag (c : List α) : (tagHatBlock c).map Prod.fst = c := by
    induction c with | nil => rfl | cons a t ih => cases t <;> [rfl; exact congrArg (a :: ·) ih]
  induction cs with | nil => rfl | cons c cs ih => simp [htag, ih]
private lemma splitFlagChunks_append_tag {α : Type*} (cs : List (List α))
    (hcs : ∀ c ∈ cs, c ≠ []) {clast : List α} (hclast : clast ≠ []) :
    splitFlagChunks (cs.flatMap tagHatBlock ++ clast.map (·, false)) = cs ++ [clast] := by
  have htag (c : List α) (hc : c ≠ []) (rest : List (α × Bool)) :
      splitFlagChunks (tagHatBlock c ++ rest) = c :: splitFlagChunks rest := by
    induction c with | nil => exact (hc rfl).elim | cons a t ih =>
      cases t <;> [simp [tagHatBlock, splitFlagChunks];
        simp only [tagHatBlock, List.cons_append, splitFlagChunks, ih (List.cons_ne_nil _ _)]]
  have hfalse : splitFlagChunks (clast.map (·, false)) = [clast] := by
    induction clast with | nil => exact (hclast rfl).elim | cons a t ih =>
      cases t with | nil => simp [splitFlagChunks] | cons x xs =>
        change (match splitFlagChunks ((x :: xs).map (·, false)) with
          | [] => [[a]] | d :: ds => (a :: d) :: ds) = [a :: x :: xs]
        rw [ih (List.cons_ne_nil x xs)]
  induction cs with | nil => simp [hfalse] | cons c cs ih =>
    rw [List.flatMap_cons, List.append_assoc, htag c (hcs c List.mem_cons_self),
      ih fun d hd ↦ hcs d (List.mem_cons_of_mem c hd), List.cons_append]
private lemma tag_splitFlagChunks {α : Type*} {xs : List (α × Bool)} (hne : xs ≠ [])
    (hlast : (xs.getLast hne).2 = false) :
    ∃ (cs : List (List α)) (clast : List α), (∀ c ∈ cs, c ≠ []) ∧ clast ≠ [] ∧
      splitFlagChunks xs = cs ++ [clast] ∧ cs.flatMap tagHatBlock ++ clast.map (·, false) = xs := by
  induction xs with | nil => exact (hne rfl).elim | cons p t ih =>
    rcases p with ⟨a, b⟩; cases t with
    | nil => simp only [List.getLast_singleton] at hlast; subst hlast
             exact ⟨[], [a], by simp, by simp, by simp [splitFlagChunks], by simp⟩
    | cons y ys =>
      have ht := List.cons_ne_nil y ys
      obtain ⟨cs', clast', hcs', hclast', hsp', happ'⟩ :=
        ih ht (by simpa [List.getLast_cons ht] using hlast)
      cases b
      · cases cs' with
        | nil => simp only [List.nil_append, List.flatMap_nil] at hsp' happ'
                 exact ⟨[], a :: clast', by simp, List.cons_ne_nil a clast',
                   by simp [splitFlagChunks, hsp'], by simp [happ']⟩
        | cons c₁ cs'' =>
          refine ⟨(a :: c₁) :: cs'', clast', fun d hd ↦ (List.mem_cons.1 hd).elim
            (· ▸ List.cons_ne_nil a c₁) fun h ↦ hcs' d (List.mem_cons_of_mem c₁ h),
            hclast', by simp [splitFlagChunks, hsp'], ?_⟩
          cases c₁ with | nil => exact (hcs' [] List.mem_cons_self rfl).elim | cons _ _ =>
            simpa [tagHatBlock] using happ'
      · exact ⟨[a] :: cs', clast', fun d hd ↦ (List.mem_cons.1 hd).elim
          (· ▸ List.cons_ne_nil a []) (hcs' d), hclast', by simp [splitFlagChunks, hsp'],
          by simpa [tagHatBlock] using happ'⟩
private lemma filterMap_tag_append {α : Type*} (cs : List (List α)) (clast : List α) :
    (cs.flatMap tagHatBlock ++ clast.map (·, false)).filterMap
        (fun p ↦ if p.2 then some p.1 else none) = cs.filterMap List.getLast? := by
  have htag (c : List α) : (tagHatBlock c).filterMap (fun p ↦ if p.2 then some p.1 else none) =
      match c.getLast? with | none => [] | some a => [a] := by
    induction c with | nil => rfl | cons a t ih =>
      cases t <;> [simp [tagHatBlock]; simpa [tagHatBlock, List.getLast?_cons_cons] using ih]
  have hcl : (clast.map (·, false)).filterMap (fun p ↦ if p.2 then some p.1 else none) = [] := by
    induction clast with | nil => rfl | cons _ _ ih => simp [ih]
  rw [List.filterMap_append, hcl, List.append_nil]
  induction cs with | nil => simp | cons c cs ih =>
    rw [List.flatMap_cons, List.filterMap_append, htag, ih]; cases h : c.getLast? <;> simp [h]
private lemma getLast_flatMap_tagHatBlock {α : Type*} {cs : List (List α)}
    (hcs : cs ≠ []) (hne : ∀ c ∈ cs, c ≠ []) :
    ∃ hne' : cs.flatMap tagHatBlock ≠ [], ((cs.flatMap tagHatBlock).getLast hne').2 = true := by
  have htag (d : List α) (hd : d ≠ []) :
      ∃ hn : tagHatBlock d ≠ [], ((tagHatBlock d).getLast hn).2 = true := by
    induction d with | nil => exact (hd rfl).elim | cons _ s ihd =>
      cases s with | nil => exact ⟨by simp [tagHatBlock], by simp [tagHatBlock]⟩ | cons x xs =>
        obtain ⟨hn, ht⟩ := ihd (List.cons_ne_nil x xs)
        exact ⟨by simp [tagHatBlock], by simpa [tagHatBlock, List.getLast_cons hn] using ht⟩
  induction cs with | nil => exact (hcs rfl).elim | cons c t ih =>
    cases t with | nil => simpa using htag c (hne c List.mem_cons_self) | cons d ds =>
      obtain ⟨ht_ne, ht_last⟩ := ih (List.cons_ne_nil d ds) fun e he ↦ hne e (by simp [he])
      exact ⟨List.append_ne_nil_of_right_ne_nil _ ht_ne,
        (congrArg Prod.snd (List.getLast_append_of_right_ne_nil _ _ ht_ne)).trans ht_last⟩
private lemma pairwise_filterMap_ofFn {α : Type*} {R : α → α → Prop} {n : ℕ}
    {f : Fin n → α × Bool}
    (hR : ∀ ℓ k : Fin n, ℓ < k → (f ℓ).2 = true → (f k).2 = true → R (f ℓ).1 (f k).1) :
    ((List.ofFn f).filterMap (fun p ↦ if p.2 then some p.1 else none)).Pairwise R := by
  induction n with | zero => simp | succ n ih =>
    rw [List.ofFn_succ, List.filterMap_cons]
    have ih' := ih fun ℓ k h ↦ hR ℓ.succ k.succ (Fin.succ_lt_succ_iff.2 h)
    cases h0 : (f 0).2
    · simpa [h0] using ih'
    · refine List.pairwise_cons.2 ⟨fun x hx ↦ ?_, ih'⟩
      obtain ⟨p, hp, hif⟩ := List.mem_filterMap.1 hx; obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hp
      cases hp2 : (f k.succ).2 <;> simp only [hp2] at hif
      · simp at hif
      · simp only [↓reduceIte, Option.some.injEq] at hif
        exact hif ▸ hR 0 k.succ (Fin.succ_pos k) h0 hp2
private lemma pairwise_of_filterMap {α : Type*} {R : α → α → Prop} {l : List (α × Bool)}
    (hp : (l.filterMap (fun p ↦ if p.2 then some p.1 else none)).Pairwise R)
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hij : i < j)
    (hti : l[i].2 = true) (htj : l[j].2 = true) : R l[i].1 l[j].1 := by
  induction l generalizing i j with | nil => simp at hi | cons p l ih =>
    cases i with
    | zero => cases j with | zero => omega | succ j' =>
      have hti' : p.2 = true := hti; have hj' : j' < l.length := Nat.lt_of_succ_lt_succ hj
      have htj' : l[j'].2 = true := htj
      simp only [List.filterMap_cons, hti', ↓reduceIte, List.pairwise_cons] at hp
      exact hp.1 _ (List.mem_filterMap.2 ⟨l[j']'hj', List.getElem_mem hj', by simp [htj']⟩)
    | succ i' => cases j with | zero => omega | succ j' =>
      rw [List.filterMap_cons] at hp
      have hp' : (l.filterMap (fun p ↦ if p.2 then some p.1 else none)).Pairwise R := by
        cases h : p.2 <;> simp only [h, ↓reduceIte] at hp; exacts [hp, hp.tail]
      exact ih hp' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
        (Nat.lt_of_succ_lt_succ hij) hti htj
private lemma pairwise_mem_ne {α : Type*} {R : α → α → Prop} (hsym : ∀ {x y}, R x y → R y x)
    {l : List α} (hl : l.Pairwise R) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : R a b := by
  induction hl with | nil => simp at ha | cons h _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    exacts [absurd rfl hne, h _ hb', hsym (h _ ha'), ih ha' hb']
private lemma nodup_flatten_of_pairwiseDisjoint {α : Type*} [DecidableEq α]
    {ps : List (OrderedList α)} (hnd : ps.Nodup)
    (hdisj : (ps.toFinset : Set (OrderedList α)).PairwiseDisjoint OrderedList.support) :
    (ps.map OrderedList.toList).flatten.Nodup := by
  induction ps with | nil => simp | cons σ ps ih =>
    rw [List.nodup_cons] at hnd; rw [List.map_cons, List.flatten_cons, List.nodup_append]
    refine ⟨σ.nodup, ih hnd.2 (hdisj.subset (by simp)), fun a ha b hb hab ↦ ?_⟩
    subst hab; obtain ⟨l, hl, hal⟩ := List.mem_flatten.1 hb
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hl
    exact Finset.disjoint_left.1 (hdisj (List.mem_toFinset.2 List.mem_cons_self)
      (List.mem_toFinset.2 (List.mem_cons_of_mem σ hτ)) fun h ↦ hnd.1 (h ▸ hτ))
      (OrderedList.mem_support_iff.2 ha) (OrderedList.mem_support_iff.2 hal)
private noncomputable def stdFlagLastToPIL {K : Type*} [Field K] {m : ℕ}
    (F : StandardFlag K (Fin.last m)) : ListPartition (Finset.univ : Finset (Fin (m + 1))) :=
  let chunks := splitFlagChunks (List.ofFn fun k : Fin (m + 1) ↦ (F.idx k, F.isHat k))
  have hfl : chunks.flatten = List.ofFn F.idx := by rw [splitFlagChunks_flatten, List.map_ofFn]; rfl
  let ⟨hnd, hpw⟩ := List.nodup_flatten.1 (by rw [hfl, List.nodup_ofFn]; exact F.bijective_idx.1)
  let partsList := chunks.attach.map fun ⟨c, hc⟩ ↦ (⟨c, hnd c hc⟩ : OrderedList (Fin (m + 1)))
  { parts := partsList.toFinset
    disjoint := fun _ h₁ _ h₂ hne' ↦ by
      simp only [Finset.mem_coe, List.mem_toFinset, partsList, List.mem_map, List.mem_attach,
        true_and, Subtype.exists] at h₁ h₂; obtain ⟨c₁, hc₁, rfl⟩ := h₁; obtain ⟨c₂, hc₂, rfl⟩ := h₂
      exact Finset.disjoint_left.2 fun a ha₁ ha₂ ↦ pairwise_mem_ne (fun h ↦ h.symm) hpw hc₁ hc₂
        (fun h ↦ hne' (OrderedList.ext h)) (OrderedList.mem_support_iff.1 ha₁)
        (OrderedList.mem_support_iff.1 ha₂)
    biUnion_support := by
      ext a; simp only [Finset.mem_biUnion, List.mem_toFinset, partsList, List.mem_map,
        List.mem_attach, true_and, Subtype.exists, OrderedList.mem_support_iff, Finset.mem_univ,
        iff_true]; obtain ⟨k, rfl⟩ := F.bijective_idx.2 a
      obtain ⟨c, hc, hm⟩ := List.mem_flatten.1 (hfl ▸ List.mem_ofFn.2 ⟨k, rfl⟩)
      exact ⟨⟨c, hnd c hc⟩, ⟨c, hc, rfl⟩, hm⟩
    nil_notMem := by
      simp only [List.mem_toFinset, partsList, List.mem_map, List.mem_attach, true_and,
        Subtype.exists]; rintro ⟨c, hc, h⟩
      exact mem_splitFlagChunks_ne_nil hc (congrArg OrderedList.toList h) }
private lemma stdFlagLastToPIL_mem_parts_iff {K : Type*} [Field K] {m : ℕ}
    (F : StandardFlag K (Fin.last m)) (σ : OrderedList (Fin (m + 1))) :
    σ ∈ (stdFlagLastToPIL F).parts ↔
      σ.toList ∈ splitFlagChunks (List.ofFn fun k : Fin (m + 1) ↦ (F.idx k, F.isHat k)) := by
  change σ ∈ (List.map _ _).toFinset ↔ _
  simp only [List.mem_toFinset, List.mem_map, List.mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨c, hc, h⟩ ↦ h ▸ hc, fun h ↦ ⟨σ.toList, h, OrderedList.ext rfl⟩⟩
private noncomputable def blockOf {m : ℕ}
    (L : ListPartition (Finset.univ : Finset (Fin (m + 1)))) (a : Fin (m + 1)) :
    OrderedList (Fin (m + 1)) := (L.existsUnique_mem (Finset.mem_univ a)).choose
private lemma blockOf_spec {m : ℕ} (L : ListPartition (Finset.univ : Finset (Fin (m + 1))))
    (a : Fin (m + 1)) :
    (blockOf L a ∈ L.parts ∧ a ∈ blockOf L a) ∧ ∀ σ, σ ∈ L.parts ∧ a ∈ σ → σ = blockOf L a :=
  (L.existsUnique_mem (Finset.mem_univ a)).choose_spec
private def listLastFin {m : ℕ} (σ : OrderedList (Fin (m + 1))) : Fin (m + 1) :=
  σ.toList.getLast?.getD 0
private lemma listLastFin_mem {m : ℕ} {L : ListPartition (Finset.univ : Finset (Fin (m + 1)))}
    {σ : OrderedList (Fin (m + 1))} (hσ : σ ∈ L.parts) :
    σ.toList.getLast? = some (listLastFin σ) ∧ listLastFin σ ∈ σ := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1
    (List.getLast?_isSome.2 (List.ne_nil_of_length_pos (L.one_le_length_of_mem hσ)))
  have hval : listLastFin σ = a := by simp [listLastFin, ha]
  exact ⟨hval ▸ ha, hval ▸ List.mem_of_getLast? ha⟩
private noncomputable def pilSortedLast {m : ℕ}
    (L : ListPartition (Finset.univ : Finset (Fin (m + 1)))) : List (Fin (m + 1)) :=
  ((L.parts.erase (blockOf L (Fin.last m))).image listLastFin).sort (· ≥ ·)
private noncomputable def pilSeq {m : ℕ}
    (L : ListPartition (Finset.univ : Finset (Fin (m + 1)))) : List (Fin (m + 1) × Bool) :=
  (((pilSortedLast L).map (blockOf L)).map OrderedList.toList).flatMap tagHatBlock ++
    (blockOf L (Fin.last m)).toList.map (·, false)
private lemma filterMap_getLast_eq_map_listLastFin {m : ℕ}
    {L : ListPartition (Finset.univ : Finset (Fin (m + 1)))}
    (l : List (OrderedList (Fin (m + 1)))) (hl : ∀ σ ∈ l, σ ∈ L.parts) :
    (l.map OrderedList.toList).filterMap List.getLast? = l.map listLastFin ∧
      ((l.map OrderedList.toList).filterMap List.getLast?).map (blockOf L) = l := by
  induction l with | nil => simp | cons σ t ih =>
    have hσ := hl σ List.mem_cons_self; have hlast := listLastFin_mem hσ
    obtain ⟨ih₁, ih₂⟩ := ih fun τ hτ ↦ hl τ (List.mem_cons_of_mem σ hτ)
    have hblk : blockOf L (listLastFin σ) = σ := ((blockOf_spec L _).2 σ ⟨hσ, hlast.2⟩).symm
    exact ⟨by simp only [List.map_cons, List.filterMap_cons, hlast.1, ih₁],
      by simp only [List.map_cons, List.filterMap_cons, hlast.1, hblk, ih₂]⟩
private lemma pilEarlierChunks_spec {m : ℕ}
    (L : ListPartition (Finset.univ : Finset (Fin (m + 1)))) :
    let earlier := (pilSortedLast L).map (blockOf L)
    (∀ σ, σ ∈ earlier ↔ σ ∈ L.parts.erase (blockOf L (Fin.last m))) ∧
      (earlier ++ [blockOf L (Fin.last m)]).toFinset = L.parts ∧
      (earlier ++ [blockOf L (Fin.last m)]).Nodup := by
  let σLast := blockOf L (Fin.last m); let earlier := (pilSortedLast L).map (blockOf L)
  have hblk {σ} (hσ : σ ∈ L.parts) : blockOf L (listLastFin σ) = σ :=
    ((blockOf_spec L _).2 σ ⟨hσ, (listLastFin_mem hσ).2⟩).symm
  have hmem (σ) : σ ∈ earlier ↔ σ ∈ L.parts.erase σLast := by
    simp only [earlier, List.mem_map, pilSortedLast, Finset.mem_sort, Finset.mem_image]
    exact ⟨fun ⟨_, ⟨τ, hτ, rfl⟩, hb⟩ ↦ (hb.symm.trans (hblk (Finset.mem_of_mem_erase hτ))) ▸ hτ,
      fun hσ ↦ ⟨listLastFin σ, ⟨σ, hσ, rfl⟩, hblk (Finset.mem_of_mem_erase hσ)⟩⟩
  have hnd : earlier.Nodup := (Finset.sort_nodup _ (· ≥ ·)).map_on fun a ha b hb hab ↦ by
    simp only [pilSortedLast, Finset.mem_sort, Finset.mem_image] at ha hb
    obtain ⟨σ₁, hσ₁, rfl⟩ := ha; obtain ⟨σ₂, hσ₂, rfl⟩ := hb
    exact congrArg listLastFin ((hblk (Finset.mem_of_mem_erase hσ₁)).symm.trans
      (hab.trans (hblk (Finset.mem_of_mem_erase hσ₂))))
  have hfin : (earlier ++ [σLast]).toFinset = L.parts := by
    ext σ; simp only [List.toFinset_append, Finset.mem_union, List.mem_toFinset, hmem,
      List.mem_singleton]
    exact ⟨fun h ↦ h.elim Finset.mem_of_mem_erase (· ▸ (blockOf_spec L (Fin.last m)).1.1),
      fun h ↦ if heq : σ = σLast then Or.inr heq else Or.inl (Finset.mem_erase.2 ⟨heq, h⟩)⟩
  exact ⟨hmem, hfin, List.nodup_append.2 ⟨hnd, List.nodup_singleton _, fun σ hσ τ hτ h ↦ by
    simp only [List.mem_singleton] at hτ; subst hτ h
    exact Finset.notMem_erase σLast L.parts ((hmem _).1 hσ)⟩⟩
private lemma pilSeq_props {m : ℕ} (L : ListPartition (Finset.univ : Finset (Fin (m + 1)))) :
    (pilSeq L).length = m + 1 ∧ ((pilSeq L).map Prod.fst).Nodup ∧
      (pilSeq L).filterMap (fun p ↦ if p.2 then some p.1 else none) = pilSortedLast L := by
  let hsp := pilEarlierChunks_spec L; let earlier := (pilSortedLast L).map (blockOf L)
  have hfst : (pilSeq L).map Prod.fst =
      ((earlier ++ [blockOf L (Fin.last m)]).map OrderedList.toList).flatten := by
    simp [pilSeq, earlier, List.map_append, flatMap_tagHatBlock_map_fst, List.map_map,
      Function.comp_def]
  have hnd : ((pilSeq L).map Prod.fst).Nodup :=
    hfst ▸ nodup_flatten_of_pairwiseDisjoint hsp.2.2 (hsp.2.1.symm ▸ L.disjoint)
  have hlen : (pilSeq L).length = m + 1 := by
    have h1 : ((pilSeq L).map Prod.fst).toFinset = Finset.univ := by
      ext a; simp only [List.mem_toFinset, Finset.mem_univ, iff_true, hfst, List.mem_flatten]
      obtain ⟨σ, ⟨hσ, haσ⟩, _⟩ := L.existsUnique_mem (Finset.mem_univ a)
      exact ⟨σ.toList, List.mem_map.2 ⟨σ, List.mem_toFinset.1 (hsp.2.1 ▸ hσ), rfl⟩, haσ⟩
    simpa [h1] using (List.toFinset_card_of_nodup hnd).symm
  refine ⟨hlen, hnd, ?_⟩
  rw [pilSeq, filterMap_tag_append, (filterMap_getLast_eq_map_listLastFin earlier
    fun σ hσ ↦ Finset.mem_of_mem_erase ((hsp.1 σ).1 hσ)).1]
  dsimp only [earlier]; rw [List.map_map]
  refine (List.map_congr_left fun a ha ↦ ?_).trans (List.map_id _)
  obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 ((Finset.mem_sort _).1 ha)
  have hτL := Finset.mem_of_mem_erase hτ
  change listLastFin (blockOf L (listLastFin τ)) = listLastFin τ
  rw [((blockOf_spec L _).2 τ ⟨hτL, (listLastFin_mem hτL).2⟩).symm]
private noncomputable def pilToStdFlagLastWithSpec (K : Type*) [Field K] (m : ℕ)
    (L : ListPartition (Finset.univ : Finset (Fin (m + 1)))) :
    {F : StandardFlag K (Fin.last m) //
      List.ofFn (fun k : Fin (m + 1) ↦ (F.idx k, F.isHat k)) = pilSeq L} :=
  let hpr := pilSeq_props L
  let idx (k : Fin (m + 1)) := ((pilSeq L)[k.val]'(by rw [hpr.1]; exact k.isLt)).1
  let isHat (k : Fin (m + 1)) := ((pilSeq L)[k.val]'(by rw [hpr.1]; exact k.isLt)).2
  have hof : List.ofFn idx = (pilSeq L).map Prod.fst := List.ext_getElem
    (by rw [List.length_ofFn, List.length_map, hpr.1])
    fun r _ _ ↦ by rw [List.getElem_ofFn, List.getElem_map]
  have hbij : Function.Bijective idx := Finite.injective_iff_bijective.1
    (List.nodup_ofFn.1 (hof ▸ hpr.2.1))
  have hhat (k : Fin (m + 1)) (hk : isHat k = true) : idx k < Fin.last m := by
    have hk' : ((pilSeq L)[k.val]'(by rw [hpr.1]; exact k.isLt)).2 = true := hk
    have hmem : idx k ∈ pilSortedLast L := hpr.2.2 ▸ List.mem_filterMap.2 ⟨_, List.getElem_mem _,
      by dsimp only [idx]; rw [ite_eq_left_iff.2 fun h ↦ absurd hk' h]⟩
    rw [pilSortedLast, Finset.mem_sort, Finset.mem_image] at hmem; obtain ⟨σ, hσ, heq⟩ := hmem
    exact lt_of_le_of_ne (Fin.le_last _) fun hlast ↦
      Finset.notMem_erase (blockOf L (Fin.last m)) L.parts
        (((blockOf_spec L (Fin.last m)).2 σ ⟨Finset.mem_of_mem_erase hσ,
          (heq.trans hlast) ▸ (listLastFin_mem (Finset.mem_of_mem_erase hσ)).2⟩) ▸ hσ)
  have hi : ∃ k, idx k = Fin.last m ∧ isHat k = false := by
    obtain ⟨k, hk⟩ := hbij.2 (Fin.last m)
    exact ⟨k, hk, Bool.eq_false_iff.2 fun h ↦ (hhat k h).ne hk⟩
  have hnohat (k ℓ : Fin (m + 1)) (hk : idx k = Fin.last m) (_ : isHat k = false)
      (hkl : k < ℓ) : isHat ℓ = false := by
    let p₁ := (((pilSortedLast L).map (blockOf L)).map OrderedList.toList).flatMap tagHatBlock
    have hp₁_no : Fin.last m ∉ p₁.map Prod.fst := fun hm ↦ by
      rw [flatMap_tagHatBlock_map_fst, List.mem_flatten] at hm
      obtain ⟨l, hl, hlast⟩ := hm; obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 hl
      have hσ_ot := (pilEarlierChunks_spec L).1 σ |>.1 hσ
      exact Finset.notMem_erase (blockOf L (Fin.last m)) L.parts
        (((blockOf_spec L (Fin.last m)).2 σ ⟨Finset.mem_of_mem_erase hσ_ot, hlast⟩) ▸ hσ_ot)
    have hk_ge : p₁.length ≤ k.val := by
      by_contra hlt; push Not at hlt
      exact hp₁_no (hk ▸ List.mem_map.2 ⟨p₁[k.val]'hlt, List.getElem_mem hlt,
        congrArg Prod.fst (List.getElem_append_left (as := p₁) hlt).symm⟩)
    have hlen_app : (pilSeq L).length =
        p₁.length + ((blockOf L (Fin.last m)).toList.map (·, false)).length := List.length_append
    have hget : (pilSeq L)[ℓ.val]'(by rw [hpr.1]; exact ℓ.isLt) =
        ((blockOf L (Fin.last m)).toList.map (·, false))[ℓ.val - p₁.length]'(by omega) :=
      List.getElem_append_right (le_trans hk_ge (Nat.le_of_lt hkl))
    change ((pilSeq L)[ℓ.val]'(by rw [hpr.1]; exact ℓ.isLt)).2 = false; rw [hget, List.getElem_map]
  have hdec (ℓ k : Fin (m + 1)) (hℓk : ℓ < k) (hℓ : isHat ℓ = true) (hk : isHat k = true) :
      idx k < idx ℓ :=
    @pairwise_of_filterMap _ (· > ·) _ (hpr.2.2 ▸ (Finset.sortedGT_sort _).pairwise)
      ℓ.val k.val (by rw [hpr.1]; exact ℓ.isLt) (by rw [hpr.1]; exact k.isLt) hℓk hℓ hk
  let F := stdFlagOfPair K idx isHat hbij hhat hi hnohat hdec
  ⟨F.1, by
    rw [F.2.1, F.2.2]
    exact List.ext_getElem (by rw [List.length_ofFn, hpr.1])
      (fun r _ _ ↦ by rw [List.getElem_ofFn])⟩
/-- Remark `\label{r:stdflagpil}`: explicit bijection between flags in standard form
(`StandardFlag K (Fin.last m)`) and
`Combinatorics.ListPartition (Finset.univ : Finset (Fin (m + 1)))` obtained by splitting the
index sequence immediately after every hat vector. -/
noncomputable def stdFlagLastEquivListPartition (K : Type*) [Field K] (m : ℕ) :
    StandardFlag K (Fin.last m) ≃ ListPartition (Finset.univ : Finset (Fin (m + 1))) where
  toFun := stdFlagLastToPIL
  invFun L := (pilToStdFlagLastWithSpec K m L).1
  left_inv F := by
    let xs : List (Fin (m + 1) × Bool) := List.ofFn fun k : Fin (m + 1) ↦ (F.idx k, F.isHat k)
    have hxs_len : xs.length = m + 1 := List.length_ofFn
    have hne : xs ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hlast_f : (xs.getLast hne).2 = false := by
      rw [List.getLast_eq_getElem, show xs[xs.length - 1]'(by omega) =
        (F.idx (Fin.last m), F.isHat (Fin.last m)) by
        dsimp only [xs]; rw [List.getElem_ofFn, show (⟨xs.length - 1, by omega⟩ : Fin (m + 1)) =
          Fin.last m from Fin.ext (by simp [hxs_len])]]
      obtain ⟨k₀, hk₀, hk₀f⟩ := F.spec.2.1
      exact (eq_or_lt_of_le (Fin.le_last k₀)).elim (· ▸ hk₀f) (F.spec.2.2.1 k₀ _ hk₀ hk₀f)
    obtain ⟨cs₀, clast₀, hcs₀_ne, hclast_ne, hsp₀, happ₀⟩ := tag_splitFlagChunks hne hlast_f
    let L := stdFlagLastToPIL F
    have hlast_in_clast₀ : Fin.last m ∈ clast₀ := by
      obtain ⟨k₀, hk₀, hk₀f⟩ := F.spec.2.1; let p₁ := cs₀.flatMap tagHatBlock
      have hlen_sum : p₁.length + (clast₀.map (·, false)).length = m + 1 := by
        have htot := (congrArg List.length happ₀).trans hxs_len; rwa [List.length_append] at htot
      have hk₀_ge : p₁.length ≤ k₀.val := by
        by_contra hlt; push Not at hlt
        obtain ⟨hp₁_ne, hp₁_true⟩ :=
          getLast_flatMap_tagHatBlock (fun h ↦ by simp [p₁, h] at hlt) hcs₀_ne
        let r : Fin (m + 1) := ⟨p₁.length - 1, by omega⟩
        have hr_hat : F.isHat r = true := by
          have hrs : (xs[r.val]'(by omega)).2 = F.isHat r := by dsimp [xs]; rw [List.getElem_ofFn]
          rw [← hrs, List.getElem_of_eq happ₀.symm (by omega),
            List.getElem_append_left (Nat.sub_lt (List.length_pos_of_ne_nil hp₁_ne) one_pos),
            ← List.getLast_eq_getElem]; exact hp₁_true
        exact (eq_or_lt_of_le (show k₀ ≤ r from Fin.le_def.2 (by dsimp [r]; omega))).elim
          (fun hkr ↦ Bool.false_ne_true (hk₀f.symm.trans (hkr ▸ hr_hat)))
          fun hlt' ↦ Bool.false_ne_true ((F.spec.2.2.1 k₀ r hk₀ hk₀f hlt').symm.trans hr_hat)
      have hlt_app : k₀.val < (p₁ ++ clast₀.map (·, false)).length := by
        rw [List.length_append, hlen_sum]; exact k₀.isLt
      have hk₀_val : ((clast₀.map (·, false))[k₀.val - p₁.length]'(by omega)).1 = Fin.last m := by
        rw [← List.getElem_append_right (as := p₁) (h₂ := hlt_app) hk₀_ge,
          ← List.getElem_of_eq happ₀.symm (by omega)]
        dsimp only [xs]; rw [List.getElem_ofFn]; exact hk₀
      rw [List.getElem_map] at hk₀_val; exact hk₀_val ▸ List.getElem_mem _
    obtain ⟨hnd, hpw⟩ := List.nodup_flatten.1 (show (splitFlagChunks xs).flatten.Nodup by
      rw [splitFlagChunks_flatten, show xs.map Prod.fst = List.ofFn F.idx by
        dsimp only [xs]; rw [List.map_ofFn]; rfl]; exact List.nodup_ofFn.2 F.bijective_idx.1)
    let clast₀Ord : OrderedList (Fin (m + 1)) := ⟨clast₀, hnd clast₀
      (by rw [hsp₀]; exact List.mem_append_right cs₀ List.mem_cons_self)⟩
    have hclast_mem : clast₀Ord ∈ L.parts := by
      rw [stdFlagLastToPIL_mem_parts_iff]; change clast₀ ∈ splitFlagChunks xs
      rw [hsp₀]; exact List.mem_append_right cs₀ List.mem_cons_self
    have hlast_eq : blockOf L (Fin.last m) = clast₀Ord :=
      ((blockOf_spec L (Fin.last m)).2 clast₀Ord ⟨hclast_mem, hlast_in_clast₀⟩).symm
    let cs₀Ord : List (OrderedList (Fin (m + 1))) := cs₀.attach.map fun ⟨c, hc⟩ ↦
      ⟨c, hnd c (by rw [hsp₀]; exact List.mem_append_left [clast₀] hc)⟩
    have htoList : cs₀Ord.map OrderedList.toList = cs₀ := by
      simp [cs₀Ord, List.map_map, Function.comp_def]
    have hcs₀_mem_iff (σ : OrderedList (Fin (m + 1))) :
        σ ∈ cs₀Ord ↔ σ ∈ L.parts.erase clast₀Ord := by
      simp only [cs₀Ord, List.mem_map, List.mem_attach, true_and, Subtype.exists]
      rw [Finset.mem_erase, stdFlagLastToPIL_mem_parts_iff]
      refine ⟨fun ⟨c, hc, hce⟩ ↦ ?_, fun ⟨hne', hc⟩ ↦ ?_⟩
      · subst hce; refine ⟨fun heq ↦ ?_, ?_⟩
        · have heq' : c = clast₀ := congrArg OrderedList.toList heq
          obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil clast₀ hclast_ne
          have hdisj : List.Disjoint c clast₀ :=
            (List.pairwise_append.1 (hsp₀ ▸ hpw)).2.2 c hc clast₀ List.mem_cons_self
          exact hdisj (heq' ▸ ha) ha
        · change c ∈ splitFlagChunks xs; rw [hsp₀]; exact List.mem_append_left [clast₀] hc
      · change σ.toList ∈ splitFlagChunks xs at hc
        rw [hsp₀, List.mem_append, List.mem_singleton] at hc
        exact ⟨σ.toList, hc.resolve_right fun h ↦ hne' (OrderedList.ext h), OrderedList.ext rfl⟩
    have hpair := filterMap_getLast_eq_map_listLastFin cs₀Ord
      fun σ hσ ↦ Finset.mem_of_mem_erase ((hcs₀_mem_iff σ).1 hσ)
    rw [htoList] at hpair
    have hgt : (cs₀.filterMap List.getLast?).Pairwise (· > ·) := by
      rw [← filterMap_tag_append cs₀ clast₀, happ₀]
      exact pairwise_filterMap_ofFn fun ℓ k hℓk hℓ hk ↦ F.spec.2.2.2.1 ℓ k hℓk hℓ hk
    have hsorted : pilSortedLast L = cs₀.filterMap List.getLast? := by
      have hS_eq : ((L.parts.erase (blockOf L (Fin.last m))).image listLastFin) =
          (cs₀.filterMap List.getLast?).toFinset := by
        ext a; simp only [Finset.mem_image, hlast_eq, ← hcs₀_mem_iff, hpair.1, List.mem_toFinset,
          List.mem_map]
      rw [pilSortedLast, hS_eq]
      exact (List.toFinset_sort (· ≥ ·) hgt.nodup).2 (hgt.imp fun h ↦ le_of_lt h)
    have hof_eq : List.ofFn (fun k : Fin (m + 1) ↦
        ((pilToStdFlagLastWithSpec K m L).1.idx k, (pilToStdFlagLastWithSpec K m L).1.isHat k)) =
        xs := (pilToStdFlagLastWithSpec K m L).2.trans (by
      change (((pilSortedLast L).map (blockOf L)).map OrderedList.toList).flatMap tagHatBlock ++
        (blockOf L (Fin.last m)).toList.map (·, false) = xs
      rw [hsorted, hpair.2, hlast_eq, htoList]; exact happ₀)
    have hpair_k (k : Fin (m + 1)) := by
      have h1 := congrArg (fun l : List (Fin (m + 1) × Bool) ↦ l[k.val]?) hof_eq
      rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact k.isLt),
        List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact k.isLt),
        Option.some.injEq, List.getElem_ofFn, List.getElem_ofFn] at h1; exact h1
    exact stdFlag_ext_idx_isHat (funext fun k ↦ congrArg Prod.fst (hpair_k k))
      (funext fun k ↦ congrArg Prod.snd (hpair_k k))
  right_inv L := by
    apply ListPartition.ext; ext σ
    rw [stdFlagLastToPIL_mem_parts_iff, (pilToStdFlagLastWithSpec K m L).2, pilSeq,
      splitFlagChunks_append_tag _ (fun c hc ↦ by
        obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hc
        exact List.ne_nil_of_length_pos (L.one_le_length_of_mem (Finset.mem_of_mem_erase
          ((pilEarlierChunks_spec L).1 τ |>.1 hτ))))
        (List.ne_nil_of_length_pos (L.one_le_length_of_mem (blockOf_spec L (Fin.last m)).1.1))]
    rw [List.mem_append, List.mem_singleton, List.mem_map]
    refine ⟨fun h ↦ h.elim (fun ⟨τ, hτ, heq⟩ ↦ OrderedList.ext heq ▸
        Finset.mem_of_mem_erase ((pilEarlierChunks_spec L).1 τ |>.1 hτ))
      (fun hlast ↦ OrderedList.ext hlast ▸ (blockOf_spec L (Fin.last m)).1.1), fun hσ ↦ ?_⟩
    exact if heq : σ = blockOf L (Fin.last m) then Or.inr (congrArg OrderedList.toList heq)
      else Or.inl ⟨σ, (pilEarlierChunks_spec L).1 σ |>.2 (Finset.mem_erase.2 ⟨heq, hσ⟩), rfl⟩
/-- Remark `\label{r:stdflagpil}` on orbits: bijection between $B_{n-1}$-orbits on
$\mathrm{Fl}_n(K^n)$ and `ListPartition (Finset.univ : Finset (Fin (m + 1)))`. -/
noncomputable def topLeftBorelOrbitEquivListPartition (K : Type*) [Field K] (m : ℕ) :
    MulAction.orbitRel.Quotient (topLeftBorel K m)
        (CompleteFlag K (m + 1) (Fin (m + 1) → K)) ≃
      ListPartition (Finset.univ : Finset (Fin (m + 1))) :=
  (topLeftBorelOrbitEquivLastStabOrbit K m).trans
    ((stdFlagEquivStabOrb K (Fin.last m)).symm.trans (stdFlagLastEquivListPartition K m))
/-- Cardinality of $B_{n-1} \backslash \mathrm{Fl}_n(K^n)$ equals $|PIL(n)|$. -/
theorem card_topLeftBorelOrbit_eq_card_listPartition (K : Type*) [Field K] (m : ℕ) :
    Nat.card (MulAction.orbitRel.Quotient (topLeftBorel K m)
        (CompleteFlag K (m + 1) (Fin (m + 1) → K))) =
      Fintype.card (ListPartition (Finset.univ : Finset (Fin (m + 1)))) := by
  rw [Nat.card_congr (topLeftBorelOrbitEquivListPartition K m), Nat.card_eq_fintype_card]
end RemarkStdFlagPIL

section CountSiResidualPIL
private def orderedListMap {α β : Type*} (f : α → β) (hf : Function.Injective f)
    (σ : OrderedList α) : OrderedList β :=
  ⟨σ.toList.map f, σ.nodup.map hf⟩
private lemma orderedListMap_support {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (σ : OrderedList α) :
    (orderedListMap f hf σ).support = σ.support.map ⟨f, hf⟩ := by
  ext b; simp [orderedListMap, OrderedList.mem_iff]
private def listPartitionMap {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (s : Finset α) (L : ListPartition s) :
    ListPartition (s.map ⟨f, hf⟩) where
  parts := L.parts.image (orderedListMap f hf)
  disjoint := fun τ₁ h₁ τ₂ h₂ hne ↦ by
    simp only [Finset.mem_coe, Finset.mem_image] at h₁ h₂
    rcases h₁ with ⟨σ₁, hσ₁, rfl⟩; rcases h₂ with ⟨σ₂, hσ₂, rfl⟩
    have hdisj := L.disjoint hσ₁ hσ₂ (fun h ↦ hne (congrArg (orderedListMap f hf) h))
    rw [Function.onFun, orderedListMap_support, orderedListMap_support, Finset.disjoint_left]
    intro b hb₁ hb₂; simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hb₁ hb₂
    rcases hb₁ with ⟨a₁, ha₁, rfl⟩; rcases hb₂ with ⟨a₂, ha₂, haeq⟩
    exact Finset.disjoint_left.mp hdisj ha₁ ((hf haeq.symm) ▸ ha₂)
  biUnion_support := by
    ext b; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_map,
      Function.Embedding.coeFn_mk]; constructor
    · rintro ⟨_, ⟨σ, hσ, rfl⟩, hb⟩; rw [orderedListMap_support, Finset.mem_map] at hb
      rcases hb with ⟨a, ha, rfl⟩; exact ⟨a, L.support_subset hσ ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩; obtain ⟨σ, ⟨hσ, haσ⟩, _⟩ := L.existsUnique_mem ha
      exact ⟨_, ⟨σ, hσ, rfl⟩, by rw [orderedListMap_support, Finset.mem_map]; exact
        ⟨a, OrderedList.mem_support_iff.mpr haσ, rfl⟩⟩
  nil_notMem := by
    simp only [Finset.mem_image]; rintro ⟨σ, hσ, heq⟩
    have hlist : σ.toList.map f = [] :=
      (congrArg OrderedList.toList heq).trans OrderedList.nil_toList
    have hnil : σ.toList = [] := List.map_eq_nil_iff.mp hlist
    exact L.nil_notMem ((OrderedList.ext_iff.mpr (hnil.trans OrderedList.nil_toList.symm)) ▸ hσ)
private lemma listPartition_map_parts {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (s : Finset α) (L : ListPartition s) :
    (listPartitionMap f hf s L).parts = L.parts.image (orderedListMap f hf) := rfl
private lemma orderIsoVal_inj {m k : ℕ} {s : Finset (Fin (m + 1))} (e : Fin (k + 1) ≃o s) :
    Function.Injective (fun ℓ ↦ (e ℓ).1) := fun _ _ h ↦ e.injective (Subtype.ext h)
private lemma card_sdiff_support_eq {m : ℕ} (i : Fin (m + 1)) (σ : OrderedList (Fin (m + 1)))
    (hσ : σ.length = m - i.val) : #(Finset.univ \ σ.support) = i.val + 1 := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    OrderedList.card_support, hσ]; omega
private noncomputable def sdiffOrderIso {m : ℕ} (i : Fin (m + 1)) (σ : OrderedList (Fin (m + 1)))
    (hσ : σ.length = m - i.val) :
    Fin (i.val + 1) ≃o (Finset.univ \ σ.support : Finset (Fin (m + 1))) :=
  (Finset.univ \ σ.support).orderIsoOfFin (card_sdiff_support_eq i σ hσ)
private noncomputable def listPartitionOrderIsoEquiv {m k : ℕ} {s : Finset (Fin (m + 1))}
    (e : Fin (k + 1) ≃o s) :
    ListPartition (Finset.univ : Finset (Fin (k + 1))) ≃ ListPartition s :=
  let toF (L : ListPartition (Finset.univ : Finset (Fin (k + 1)))) : ListPartition s :=
    let L' := listPartitionMap (fun ℓ ↦ (e ℓ).1) (orderIsoVal_inj e) Finset.univ L
    ⟨L'.parts, L'.disjoint, by
      rw [L'.biUnion_support]; ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and]
      exact ⟨fun ⟨ℓ, h⟩ ↦ h ▸ (e ℓ).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩, L'.nil_notMem⟩
  have hinj_ord : Function.Injective (orderedListMap (fun ℓ ↦ (e ℓ).1) (orderIsoVal_inj e)) :=
    fun _ _ hs ↦ OrderedList.ext ((List.map_injective_iff.2 (orderIsoVal_inj e))
      (congrArg OrderedList.toList hs))
  have hinj : Function.Injective toF := fun L₁ L₂ h ↦ ListPartition.ext (by
    have hp : L₁.parts.image (orderedListMap (fun ℓ ↦ (e ℓ).1) (orderIsoVal_inj e)) =
        L₂.parts.image (orderedListMap (fun ℓ ↦ (e ℓ).1) (orderIsoVal_inj e)) :=
      congrArg ListPartition.parts h
    ext σ; have hmem (L : ListPartition (Finset.univ : Finset (Fin (k + 1)))) :
        orderedListMap (fun ℓ ↦ (e ℓ).1) (orderIsoVal_inj e) σ ∈
          L.parts.image (orderedListMap (fun ℓ ↦ (e ℓ).1) (orderIsoVal_inj e)) ↔ σ ∈ L.parts :=
      ⟨fun hm ↦ by obtain ⟨τ, hτ, heq⟩ := Finset.mem_image.1 hm; exact hinj_ord heq ▸ hτ,
        Finset.mem_image_of_mem _⟩
    rw [← hmem L₁, hp, hmem L₂])
  have hcard : Fintype.card (ListPartition (Finset.univ : Finset (Fin (k + 1)))) =
      Fintype.card (ListPartition s) := by
    rw [card_listPartition_fin, card_listPartition, show #s = k + 1 from Fintype.card_coe s ▸
      (Fintype.card_congr e.toEquiv).symm.trans (Fintype.card_fin (k + 1))]
  Equiv.ofBijective toF ((Fintype.bijective_iff_injective_and_card toF).2 ⟨hinj, hcard⟩)
/-- The unique minimal-length right coset representative $w \in {}^LW$ of $W_L \backslash W$
($W_L = \mathfrak{S}_{i + 1}$) sending the positions of `σ` to $i + 1, \dots, m$ and preserving
order on the complement. -/
noncomputable def leviMinCosetRep {m : ℕ} (i : Fin (m + 1)) (σ : OrderedList (Fin (m + 1)))
    (hσ : σ.length = m - i.val) : Equiv.Perm (Fin (m + 1)) :=
  let e := sdiffOrderIso i σ hσ
  let uFun (x : Fin (m + 1)) : Fin (m + 1) :=
    if hx : x.val ≤ i.val then (e ⟨x.val, by omega⟩).1
    else σ.toList[x.val - (i.val + 1)]'(by have hlen : σ.toList.length = m - i.val := hσ; omega)
  have hinj : Function.Injective uFun := fun x₁ x₂ h ↦ by
    dsimp only [uFun] at h; split_ifs at h with h₁ h₂ h₂
    · exact Fin.ext (by simpa using congrArg Fin.val (e.injective (Subtype.ext h)))
    · exact ((Finset.mem_sdiff.1 (e ⟨x₁.val, by omega⟩).2).2
        (h ▸ OrderedList.mem_support_iff.2 (List.getElem_mem _))).elim
    · exact ((Finset.mem_sdiff.1 (e ⟨x₂.val, by omega⟩).2).2
        (h.symm ▸ OrderedList.mem_support_iff.2 (List.getElem_mem _))).elim
    · have heq := σ.nodup.getElem_inj_iff.1 h; exact Fin.ext (by omega)
  (Equiv.ofBijective uFun (Finite.injective_iff_bijective.1 hinj)).symm
/-- On $x \le i$, `(leviMinCosetRep i σ hσ)⁻¹` is strictly increasing (`w ∈ ^L W`). -/
theorem leviMinCosetRep_strictMonoOn_inv {m : ℕ} (i : Fin (m + 1))
    (σ : OrderedList (Fin (m + 1))) (hσ : σ.length = m - i.val) :
    StrictMonoOn (⇑(leviMinCosetRep i σ hσ)⁻¹) {x : Fin (m + 1) | x ≤ i} := by
  intro a ha b hb hab; have ha' : a.val ≤ i.val := ha; have hb' : b.val ≤ i.val := hb
  change ((Equiv.ofBijective _ _).symm.symm a) < ((Equiv.ofBijective _ _).symm.symm b)
  simp only [Equiv.symm_symm, Equiv.ofBijective_apply, ha', ↓reduceDIte, hb']
  exact Subtype.mk_lt_mk.1 ((sdiffOrderIso i σ hσ).strictMono (Fin.mk_lt_mk.2 hab))
/-- On $t : \mathrm{Fin}\,(m - i)$, `(leviMinCosetRep i σ hσ)⁻¹` evaluates to `σ.toList[t]`. -/
theorem leviMinCosetRep_inv_apply_gt {m : ℕ} (i : Fin (m + 1))
    (σ : OrderedList (Fin (m + 1))) (hσ : σ.length = m - i.val) (t : Fin (m - i.val)) :
    (leviMinCosetRep i σ hσ)⁻¹ ⟨i.val + 1 + t.val, by omega⟩ =
      σ.toList[t.val]'(by have hlen : σ.toList.length = m - i.val := hσ; omega) := by
  dsimp only [leviMinCosetRep]; rw [Equiv.Perm.inv_def, Equiv.symm_symm, Equiv.ofBijective_apply]
  split_ifs with h <;> [exfalso; simp only [Nat.add_sub_cancel_left]]; dsimp at h; omega
private noncomputable def stdFlagDistinguished {K : Type*} [Field K] {m : ℕ}
    {i : Fin (m + 1)} (F : StandardFlag K i) : OrderedList (Fin (m + 1)) :=
  ⟨List.ofFn (fun t : Fin (m - i.val) ↦ F.perm⁻¹ ⟨i.val + 1 + t.val, by omega⟩),
    List.nodup_ofFn.2 fun a b h ↦ Fin.ext (by
      have hv := congrArg Fin.val (F.perm⁻¹.injective h); dsimp at hv; omega)⟩
private lemma mem_stdFlagDistinguished_iff {K : Type*} [Field K] {m : ℕ}
    {i : Fin (m + 1)} (F : StandardFlag K i) (k : Fin (m + 1)) :
    k ∈ (stdFlagDistinguished F).support ↔ i < F.idx k := by
  simp only [stdFlagDistinguished, OrderedList.support_mk, List.mem_toFinset, List.mem_ofFn]
  refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun hlt ↦ ?_⟩
  · have hpk : F.perm k = ⟨i.val + 1 + t.val, by omega⟩ := F.perm.eq_symm_apply.1 ht.symm
    rw [F.perm_apply] at hpk; rw [hpk]
    exact Fin.lt_def.2 (Nat.lt_of_lt_of_le (Nat.lt_succ_self i.val) (Nat.le_add_right _ _))
  · have hlt' : i.val < (F.idx k).val := hlt
    exact ⟨⟨(F.idx k).val - (i.val + 1), by omega⟩, by
      rw [show (⟨i.val + 1 + ((F.idx k).val - (i.val + 1)), by omega⟩ : Fin (m + 1)) = F.perm k
        from by rw [F.perm_apply]; exact Fin.ext (Nat.add_sub_cancel' hlt')]
      exact F.perm.symm_apply_apply k⟩
private noncomputable def stdFlagRestrictLastWithSpec {K : Type*} [Field K] {m : ℕ}
    {i : Fin (m + 1)} (F : StandardFlag K i) :
    let e := sdiffOrderIso i (stdFlagDistinguished F) List.length_ofFn
    {G : StandardFlag K (Fin.last i.val) //
      (∀ ℓ : Fin (i.val + 1), (G.idx ℓ).val = (F.idx (e ℓ).1).val) ∧
      (∀ ℓ : Fin (i.val + 1), G.isHat ℓ = F.isHat (e ℓ).1)} :=
  let e := sdiffOrderIso i (stdFlagDistinguished F) List.length_ofFn
  let idx (ℓ : Fin (i.val + 1)) : Fin (i.val + 1) := ⟨(F.idx (e ℓ).1).val, by
    have hle : F.idx (e ℓ).1 ≤ i := by_contra fun hlt ↦
      (Finset.mem_sdiff.1 (e ℓ).2).2 ((mem_stdFlagDistinguished_iff F (e ℓ).1).2 (not_le.1 hlt))
    have : (F.idx (e ℓ).1).val ≤ i.val := hle; omega⟩
  let G := stdFlagOfPair K idx (fun ℓ ↦ F.isHat (e ℓ).1)
    (Finite.injective_iff_bijective.1 fun _ _ heq ↦ by
      have hv := congrArg Fin.val heq; dsimp only [idx] at hv
      exact e.injective (Subtype.ext (F.bijective_idx.1 (Fin.ext hv))))
    (fun ℓ hℓ ↦ F.spec.1 _ hℓ)
    (by obtain ⟨k, hk, hkf⟩ := F.spec.2.1
        have hks : k ∈ Finset.univ \ (stdFlagDistinguished F).support :=
          Finset.mem_sdiff.2 ⟨Finset.mem_univ k, fun hm ↦ by
            have hlt := (mem_stdFlagDistinguished_iff F k).1 hm
            rw [hk] at hlt
            exact lt_irrefl _ hlt⟩
        exact ⟨e.symm ⟨k, hks⟩, Fin.ext (by simp [idx, hk]), by simp [hkf]⟩)
    (fun k ℓ hk hkf hkl ↦ by
      have hv := congrArg Fin.val hk; dsimp only [idx] at hv
      exact F.spec.2.2.1 _ _ (Fin.ext hv) hkf (Subtype.mk_lt_mk.1 (e.strictMono hkl)))
    (fun ℓ k hℓk hℓ hk ↦ F.spec.2.2.2.1 _ _ (Subtype.mk_lt_mk.1 (e.strictMono hℓk)) hℓ hk)
  ⟨G.1, fun ℓ ↦ congrArg Fin.val (congrFun G.2.1 ℓ), fun ℓ ↦ congrFun G.2.2 ℓ⟩
/-- Equation `\label{eq:Phidefn}`: restricting an $i$-standard flag `F` to
the indices $\{k \mid F.\mathrm{idx}\,k \le i\}$ gives a flag in `StandardFlag K (Fin.last i.val)`.
-/
noncomputable def stdFlagRestrictLast {K : Type*} [Field K] {m : ℕ}
    {i : Fin (m + 1)} (F : StandardFlag K i) : StandardFlag K (Fin.last i.val) :=
  (stdFlagRestrictLastWithSpec F).1
private noncomputable def resSubFlag (K : Type*) [Field K] {m : ℕ} {i : Fin (m + 1)}
    (p : ResidualListPartition (Finset.univ : Finset (Fin (m + 1))) (m - i.val)) :
    StandardFlag K (Fin.last i.val) :=
  (stdFlagLastEquivListPartition K i.val).symm
    ((listPartitionOrderIsoEquiv (sdiffOrderIso i p.distinguished p.distinguished_length)).symm
      p.rest)
private lemma mem_distinguished_of_notMem_sdiff {m : ℕ} {i : Fin (m + 1)}
    {p : ResidualListPartition (Finset.univ : Finset (Fin (m + 1))) (m - i.val)} {k : Fin (m + 1)}
    (hk : k ∉ Finset.univ \ p.distinguished.support) : k ∈ p.distinguished.toList :=
  by_contra fun hn ↦ hk (Finset.mem_sdiff.2
    ⟨Finset.mem_univ k, by simp [OrderedList.mem_support_iff, OrderedList.mem_iff, hn]⟩)
private noncomputable def residualIdx (K : Type*) [Field K] {m : ℕ} {i : Fin (m + 1)}
    (p : ResidualListPartition (Finset.univ : Finset (Fin (m + 1))) (m - i.val))
    (k : Fin (m + 1)) : Fin (m + 1) :=
  let e := sdiffOrderIso i p.distinguished p.distinguished_length
  if hk : k ∈ Finset.univ \ p.distinguished.support then
    ⟨((resSubFlag K p).idx (e.symm ⟨k, hk⟩)).val, by omega⟩
  else ⟨i.val + 1 + p.distinguished.toList.idxOf k, by
    have hlt := List.idxOf_lt_length_of_mem (mem_distinguished_of_notMem_sdiff hk)
    have hlen : p.distinguished.toList.length = m - i.val := p.distinguished_length; omega⟩
private noncomputable def residualIsHat (K : Type*) [Field K] {m : ℕ} {i : Fin (m + 1)}
    (p : ResidualListPartition (Finset.univ : Finset (Fin (m + 1))) (m - i.val))
    (k : Fin (m + 1)) : Bool :=
  if hk : k ∈ Finset.univ \ p.distinguished.support then
    (resSubFlag K p).isHat ((sdiffOrderIso i p.distinguished p.distinguished_length).symm ⟨k, hk⟩)
  else false
private noncomputable def residualToStdFlagWithSpec (K : Type*) [Field K] {m : ℕ} {i : Fin (m + 1)}
    (p : ResidualListPartition (Finset.univ : Finset (Fin (m + 1))) (m - i.val)) :
    {F : StandardFlag K i // F.idx = residualIdx K p ∧ F.isHat = residualIsHat K p} :=
  let e := sdiffOrderIso i p.distinguished p.distinguished_length
  stdFlagOfPair K (residualIdx K p) (residualIsHat K p)
    (Finite.injective_iff_bijective.1 fun k₁ k₂ h ↦ by
      have hv := congrArg Fin.val h; dsimp only [residualIdx] at hv
      split_ifs at hv with hk₁ hk₂ hk₂
      · exact congrArg Subtype.val (e.symm.injective
          ((resSubFlag K p).bijective_idx.1 (Fin.ext hv)))
      · dsimp at hv; omega
      · dsimp at hv; omega
      · dsimp at hv; exact (List.idxOf_inj (mem_distinguished_of_notMem_sdiff hk₁)).1 (by omega))
    (fun k hk ↦ by
      dsimp only [residualIsHat, residualIdx] at hk ⊢; split_ifs at hk with hks
      simp only [hks, ↓reduceDIte]; exact (resSubFlag K p).spec.1 _ hk)
    (by obtain ⟨ℓ₀, hℓ₀, hℓ₀f⟩ := (resSubFlag K p).spec.2.1
        exact ⟨(e ℓ₀).1, by simp [residualIdx, e, (e ℓ₀).2, hℓ₀, Fin.last],
          by simp [residualIsHat, e, (e ℓ₀).2, hℓ₀f]⟩)
    (fun k ℓ hk hkf hkl ↦ by
      dsimp only [residualIsHat, residualIdx] at hk hkf ⊢
      by_cases hℓs : ℓ ∈ Finset.univ \ p.distinguished.support
      · have hks : k ∈ Finset.univ \ p.distinguished.support := by_contra fun hn ↦ by
          simp only [hn, ↓reduceDIte] at hk; have hv := congrArg Fin.val hk; dsimp at hv; omega
        simp only [hks, ↓reduceDIte] at hk hkf; simp only [hℓs, ↓reduceDIte]
        have hv := congrArg Fin.val hk; dsimp at hv
        exact (resSubFlag K p).spec.2.2.1 _ _ (Fin.ext hv) hkf
          (e.symm.strictMono (Subtype.mk_lt_mk.2 hkl))
      · simp only [hℓs, ↓reduceDIte])
    (fun ℓ k hℓk hℓ hk ↦ by
      dsimp only [residualIsHat, residualIdx] at hℓ hk ⊢; split_ifs at hℓ hk with hℓs hks
      simp only [hℓs, hks, ↓reduceDIte]
      exact (resSubFlag K p).spec.2.2.2.1 _ _ (e.symm.strictMono (Subtype.mk_lt_mk.2 hℓk)) hℓ hk)
/-- Proposition `\label{p:countSi}` and Equation `\label{eq:Phidefn}`: explicit bijection
between flags in $i$-standard form (`StandardFlag K i`) and residual list partitions
`ResidualListPartition (Finset.univ : Finset (Fin (m + 1))) (m - i.val)`. -/
noncomputable def stdFlagEquivResidualListPartition (K : Type*) [Field K] (m : ℕ)
    (i : Fin (m + 1)) : StandardFlag K i ≃
      ResidualListPartition (Finset.univ : Finset (Fin (m + 1))) (m - i.val) where
  toFun F :=
    { distinguished := stdFlagDistinguished F, distinguished_subset := Finset.subset_univ _
      distinguished_length := List.length_ofFn
      rest := listPartitionOrderIsoEquiv (sdiffOrderIso i (stdFlagDistinguished F) List.length_ofFn)
        (stdFlagLastEquivListPartition K i.val (stdFlagRestrictLast F)) }
  invFun p := (residualToStdFlagWithSpec K p).1
  left_inv F := by
    let σ := stdFlagDistinguished F; let e := sdiffOrderIso i σ List.length_ofFn
    let p : ResidualListPartition (Finset.univ : Finset (Fin (m + 1))) (m - i.val) :=
      { distinguished := σ, distinguished_subset := Finset.subset_univ _
        distinguished_length := List.length_ofFn
        rest := listPartitionOrderIsoEquiv e
          (stdFlagLastEquivListPartition K i.val (stdFlagRestrictLast F)) }
    have hF_res : resSubFlag K p = stdFlagRestrictLast F := by
      dsimp only [resSubFlag, p]
      rw [show sdiffOrderIso i p.distinguished p.distinguished_length = e from rfl,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    have hres := (residualToStdFlagWithSpec K p).2
    refine stdFlag_ext_idx_isHat (funext fun k ↦ ?_) (funext fun k ↦ ?_)
    · rw [hres.1]; apply Fin.ext; dsimp only [residualIdx]; split_ifs with hk
      · change ((resSubFlag K p).idx (e.symm ⟨k, hk⟩)).val = (F.idx k).val; rw [hF_res]
        exact ((stdFlagRestrictLastWithSpec F).2.1 (e.symm ⟨k, hk⟩)).trans
          (congrArg (fun x ↦ (F.idx x.1).val) (e.apply_symm_apply ⟨k, hk⟩))
      · have hgt : i < F.idx k := (mem_stdFlagDistinguished_iff F k).1
          (by_contra fun hn ↦ hk (Finset.mem_sdiff.2 ⟨Finset.mem_univ k, hn⟩))
        let t : ℕ := (F.idx k).val - (i.val + 1)
        have ht : t < σ.toList.length := by
          change t < (List.ofFn _).length; rw [List.length_ofFn]; omega
        have hget : σ.toList[t]'ht = k := by
          change (List.ofFn fun t : Fin (m - i.val) ↦ F.perm⁻¹ ⟨i.val + 1 + t.val, by omega⟩)[t]'(
            by simpa [σ, stdFlagDistinguished] using ht) = k
          rw [List.getElem_ofFn, show (⟨i.val + 1 + t, by omega⟩ : Fin (m + 1)) = F.perm k from
            by rw [F.perm_apply]; exact Fin.ext (Nat.add_sub_cancel' hgt)]
          exact F.perm.symm_apply_apply k
        have hidxOf : σ.toList.idxOf k = t := σ.nodup.getElem_inj_iff.1
          ((List.getElem_idxOf (List.idxOf_lt_length_of_mem (hget ▸ List.getElem_mem ht))).trans
            hget.symm)
        change i.val + 1 + σ.toList.idxOf k = (F.idx k).val
        rw [hidxOf]; exact Nat.add_sub_cancel' hgt
    · rw [hres.2]; dsimp only [residualIsHat]; split_ifs with hk
      · change (resSubFlag K p).isHat (e.symm ⟨k, hk⟩) = F.isHat k; rw [hF_res]
        exact ((stdFlagRestrictLastWithSpec F).2.2 (e.symm ⟨k, hk⟩)).trans
          (congrArg (fun x ↦ F.isHat x.1) (e.apply_symm_apply ⟨k, hk⟩))
      · symm; by_contra htrue; have hlt := F.spec.1 k (Bool.eq_true_of_not_eq_false htrue)
        exact hk (Finset.mem_sdiff.2 ⟨Finset.mem_univ k,
          fun hm ↦ (lt_asymm hlt ((mem_stdFlagDistinguished_iff F k).1 hm)).elim⟩)
  right_inv p := by
    let F := (residualToStdFlagWithSpec K p).1; have hF := (residualToStdFlagWithSpec K p).2
    let e := sdiffOrderIso i p.distinguished p.distinguished_length; let F_res := resSubFlag K p
    have hdist : stdFlagDistinguished F = p.distinguished := OrderedList.ext (List.ext_getElem
      (by have hlen : p.distinguished.toList.length = m - i.val := p.distinguished_length
          change (List.ofFn _).length = _; rw [List.length_ofFn, hlen])
      fun t ht₁ ht₂ ↦ by
        have hlen : p.distinguished.toList.length = m - i.val := p.distinguished_length
        have hlt : t < m - i.val := hlen ▸ ht₂; let k := p.distinguished.toList[t]'ht₂
        have hk_nmem : k ∉ Finset.univ \ p.distinguished.support := fun hm ↦
          (Finset.mem_sdiff.1 hm).2 (OrderedList.mem_support_iff.2 (List.getElem_mem ht₂))
        have hidxOf : p.distinguished.toList.idxOf k = t := p.distinguished.nodup.getElem_inj_iff.1
          (List.getElem_idxOf (List.idxOf_lt_length_of_mem (List.getElem_mem ht₂)))
        have hFk : F.perm k = ⟨i.val + 1 + t, by omega⟩ := by
          rw [F.perm_apply, hF.1]; dsimp only [residualIdx] at hk_nmem ⊢
          simp only [hk_nmem, ↓reduceDIte, hidxOf]
        dsimp only [stdFlagDistinguished] at ht₁ ⊢
        rw [List.getElem_ofFn, ← hFk, Equiv.Perm.inv_def, F.perm.symm_apply_apply])
    rw [ResidualListPartition.ext_iff']; refine ⟨hdist, ?_⟩
    let eF := sdiffOrderIso i (stdFlagDistinguished F) List.length_ofFn
    have heq_iso (ℓ : Fin (i.val + 1)) : (eF ℓ).1 = (e ℓ).1 := by
      have hgen : ∀ (s₁ s₂ : Finset (Fin (m + 1))) (_ : s₁ = s₂) (h₁ : #s₁ = i.val + 1)
          (h₂ : #s₂ = i.val + 1), (s₁.orderIsoOfFin h₁ ℓ).1 = (s₂.orderIsoOfFin h₂ ℓ).1 := by
        rintro s₁ _ rfl _ _; rfl
      exact hgen _ _ (by rw [hdist]) _ _
    have hF_res_eq : stdFlagRestrictLast F = F_res :=
      stdFlag_ext_idx_isHat (funext fun ℓ ↦ Fin.ext (by
        change ((stdFlagRestrictLastWithSpec F).1.idx ℓ).val = (F_res.idx ℓ).val
        rw [(stdFlagRestrictLastWithSpec F).2.1 ℓ]; change (F.idx (eF ℓ).1).val = _
        rw [heq_iso ℓ, hF.1]; dsimp only [residualIdx]; simp only [(e ℓ).2, ↓reduceDIte]
        exact congrArg (fun x ↦ (F_res.idx x).val) (e.symm_apply_apply ℓ)))
      (funext fun ℓ ↦ by
        change (stdFlagRestrictLastWithSpec F).1.isHat ℓ = F_res.isHat ℓ
        rw [(stdFlagRestrictLastWithSpec F).2.2 ℓ]; change F.isHat (eF ℓ).1 = _
        rw [heq_iso ℓ, hF.2]; dsimp only [residualIsHat]; simp only [(e ℓ).2, ↓reduceDIte]
        exact congrArg F_res.isHat (e.symm_apply_apply ℓ))
    change (listPartitionOrderIsoEquiv eF
      (stdFlagLastEquivListPartition K i.val (stdFlagRestrictLast F))).parts = p.rest.parts
    rw [hF_res_eq]
    have h1 : (listPartitionOrderIsoEquiv eF (stdFlagLastEquivListPartition K i.val F_res)).parts =
        (listPartitionOrderIsoEquiv e (stdFlagLastEquivListPartition K i.val F_res)).parts := by
      change (listPartitionMap _ (orderIsoVal_inj eF) Finset.univ _).parts =
        (listPartitionMap _ (orderIsoVal_inj e) Finset.univ _).parts
      rw [listPartition_map_parts, listPartition_map_parts]
      exact Finset.image_congr fun _ _ ↦ OrderedList.ext (List.map_congr_left fun ℓ _ ↦ heq_iso ℓ)
    rw [h1, show F_res = (stdFlagLastEquivListPartition K i.val).symm
      ((listPartitionOrderIsoEquiv e).symm p.rest) from rfl, Equiv.apply_symm_apply]
    exact congrArg ListPartition.parts ((listPartitionOrderIsoEquiv e).apply_symm_apply p.rest)
/-- The distinguished ordered list of `stdFlagEquivResidualListPartition K m i F` equals
$w^{-1} \cdot (i + 1, \dots, n)$. -/
theorem stdFlagEquivResidualListPartition_distinguished (K : Type*) [Field K] (m : ℕ)
    (i : Fin (m + 1)) (F : StandardFlag K i) :
    (stdFlagEquivResidualListPartition K m i F).distinguished.toList =
      List.ofFn (fun t : Fin (m - i.val) ↦ F.perm⁻¹ ⟨i.val + 1 + t.val, by omega⟩) := by rfl
/-- Equation `\label{eq:Phidefn}`: the residual `ListPartition` component is the image of
`stdFlagLastEquivListPartition` applied to `stdFlagRestrictLast F` under
`(leviMinCosetRep i ... )⁻¹`. -/
theorem stdFlagEquivResidualListPartition_rest_parts (K : Type*) [Field K] (m : ℕ)
    (i : Fin (m + 1)) (F : StandardFlag K i) :
    let p := stdFlagEquivResidualListPartition K m i F
    let w := leviMinCosetRep i p.distinguished p.distinguished_length
    p.rest.parts =
      (stdFlagLastEquivListPartition K i.val (stdFlagRestrictLast F)).parts.image
        (fun σ ↦ ⟨σ.toList.map (fun ℓ : Fin (i.val + 1) ↦ w⁻¹ ⟨ℓ.val, by omega⟩), σ.nodup.map
          fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val ((w⁻¹).injective h))⟩) := by
  intro p w; dsimp only [p]
  change (listPartitionMap
    (fun ℓ ↦ (sdiffOrderIso i (stdFlagDistinguished F) List.length_ofFn ℓ).1)
    (orderIsoVal_inj _) Finset.univ _).parts = _
  rw [listPartition_map_parts]
  refine Finset.image_congr fun σ _ ↦ OrderedList.ext (List.map_congr_left fun ℓ _ ↦ ?_)
  have hle : ℓ.val ≤ i.val := Nat.le_of_lt_succ ℓ.isLt
  change (sdiffOrderIso i (stdFlagDistinguished F) List.length_ofFn ℓ).1 =
    if hx : ℓ.val ≤ i.val then
      (sdiffOrderIso i (stdFlagDistinguished F) List.length_ofFn ⟨ℓ.val, _⟩).1 else _
  simp only [hle, ↓reduceDIte]
/-- When $i < \mathrm{last}$, `stdFlagEquivWithListOfLength` identifies `StandardFlag K i`
with `listPartitionWithListOfLength`. -/
noncomputable def stdFlagEquivWithListOfLength (K : Type*) [Field K] {m : ℕ}
    {i : Fin (m + 1)} (hi : i < Fin.last m) : StandardFlag K i ≃
      listPartitionWithListOfLength (Finset.univ : Finset (Fin (m + 1))) (m - i.val) :=
  (stdFlagEquivResidualListPartition K m i).trans
    (withListOfLengthEquivResidual (by have : i.val < m := hi; omega)).symm
/-- Proposition `\label{p:countSi}` on orbits: $S_i \backslash \mathrm{Fl}_n(K^n) \simeq
PIL_{\mathrm{res}}(n, n - i)$. -/
noncomputable def stabOrbitEquivResidualListPartition (K : Type*) [Field K] (m : ℕ)
    (i : Fin (m + 1)) : MulAction.orbitRel.Quotient (borelLineStab K i)
        (CompleteFlag K (m + 1) (Fin (m + 1) → K)) ≃
      ResidualListPartition (Finset.univ : Finset (Fin (m + 1))) (m - i.val) :=
  (stdFlagEquivStabOrb K i).symm.trans (stdFlagEquivResidualListPartition K m i)
/-- When $i < \mathrm{last}$, $S_i \backslash \mathrm{Fl}_n(K^n) \simeq PIL(n, n - i)$. -/
noncomputable def stabOrbitEquivWithListOfLength (K : Type*) [Field K] {m : ℕ}
    {i : Fin (m + 1)} (hi : i < Fin.last m) :
    MulAction.orbitRel.Quotient (borelLineStab K i) (CompleteFlag K (m + 1) (Fin (m + 1) → K)) ≃
      listPartitionWithListOfLength (Finset.univ : Finset (Fin (m + 1))) (m - i.val) :=
  (stdFlagEquivStabOrb K i).symm.trans (stdFlagEquivWithListOfLength K hi)
/-- Equation `\label{eq:countSi}`: $|S_i \backslash \mathrm{Fl}_{m + 1}(K^{m + 1})|$ equals
$|PIL_{\mathrm{res}}(m + 1, m - i)|$. -/
theorem card_stabOrbit_eq_card_residualListPartition (K : Type*) [Field K] (m : ℕ)
    (i : Fin (m + 1)) :
    Nat.card (MulAction.orbitRel.Quotient (borelLineStab K i)
        (CompleteFlag K (m + 1) (Fin (m + 1) → K))) =
      Fintype.card (ResidualListPartition (Finset.univ : Finset (Fin (m + 1))) (m - i.val)) := by
  rw [Nat.card_congr (stabOrbitEquivResidualListPartition K m i), Nat.card_eq_fintype_card]
end CountSiResidualPIL

section GeneratingFunctionsAndRecursions
/-- The number of $S_i$-orbits on $\mathrm{Fl}_n(K^n)$, i.e. $|S_i \backslash \mathcal{B}_n|$. -/
noncomputable def stabOrbitCount (K : Type*) [Field K] {n : ℕ} (i : Fin n) : ℕ :=
  Nat.card (MulAction.orbitRel.Quotient (borelLineStab K i) (CompleteFlag K n (Fin n → K)))
/-- Definitional unfolding of `stabOrbitCount`. -/
theorem stabOrbitCount_def (K : Type*) [Field K] {n : ℕ} (i : Fin n) : stabOrbitCount K i =
    Nat.card (MulAction.orbitRel.Quotient (borelLineStab K i) (CompleteFlag K n (Fin n → K))) := by
  rfl
/-- The number of $B_m$-orbits on $\mathrm{Fl}_{m + 1}(K^{m + 1})$, i.e.
$|B_{n - 1} \backslash \mathcal{B}_n|$. -/
noncomputable def topLeftBorelOrbitCount (K : Type*) [Field K] (m : ℕ) : ℕ :=
  Nat.card (MulAction.orbitRel.Quotient (topLeftBorel K m)
    (CompleteFlag K (m + 1) (Fin (m + 1) → K)))
/-- Definitional unfolding of `topLeftBorelOrbitCount`. -/
theorem topLeftBorelOrbitCount_def (K : Type*) [Field K] (m : ℕ) : topLeftBorelOrbitCount K m =
    Nat.card (MulAction.orbitRel.Quotient (topLeftBorel K m)
      (CompleteFlag K (m + 1) (Fin (m + 1) → K))) := by rfl
/-- The number of diagonal $\mathrm{GL}_n(K)$-orbits on
$\mathrm{Fl}_n(K^n) \times \mathrm{Fl}_n(K^n) \times \mathbb{P}(K^n)$. -/
noncomputable def glDiagTripleOrbitCount (K : Type*) [Field K] (n : ℕ) : ℕ :=
  Nat.card (MulAction.orbitRel.Quotient (GL (Fin n) K) (CompleteFlag K n (Fin n → K) ×
    CompleteFlag K n (Fin n → K) × Projectivization K (Fin n → K)))
/-- Definitional unfolding of `glDiagTripleOrbitCount`. -/
theorem glDiagTripleOrbitCount_def (K : Type*) [Field K] (n : ℕ) : glDiagTripleOrbitCount K n =
    Nat.card (MulAction.orbitRel.Quotient (GL (Fin n) K) (CompleteFlag K n (Fin n → K) ×
      CompleteFlag K n (Fin n → K) × Projectivization K (Fin n → K))) := by rfl
/-- The shifted orbit count $|S_{n - i} \backslash \mathcal{B}_n|$ (`Prop \label{p:egfforSi}`),
adopting $S_0 = B$ at $i = n$ and $0$ for $n < i$. -/
noncomputable def shiftedCount (K : Type*) [Field K] (n i : ℕ) : ℕ :=
  if h : i < n then stabOrbitCount K (⟨n - i - 1, by omega⟩ : Fin n)
  else if i = n then Nat.card (MulAction.orbitRel.Quotient
    (TauCeti.upperTriangularGroup (Fin n) K) (CompleteFlag K n (Fin n → K))) else 0
/-- Evaluation of `shiftedCount K n i` when $i < n$. -/
theorem shiftedCount_of_lt (K : Type*) [Field K] {n i : ℕ} (h : i < n) :
    shiftedCount K n i = stabOrbitCount K (⟨n - i - 1, by omega⟩ : Fin n) := by
  dsimp only [shiftedCount]; simp only [h, ↓reduceDIte]
/-- Evaluation of `shiftedCount K n n` under the convention $S_0 = B$. -/
theorem shiftedCount_self (K : Type*) [Field K] (n : ℕ) : shiftedCount K n n = Nat.card
    (MulAction.orbitRel.Quotient (TauCeti.upperTriangularGroup (Fin n) K)
      (CompleteFlag K n (Fin n → K))) := by simp [shiftedCount]
/-- Evaluation of `shiftedCount K n i` when $n < i$. -/
theorem shiftedCount_of_gt (K : Type*) [Field K] {n i : ℕ} (h : n < i) :
    shiftedCount K n i = 0 := by simp [shiftedCount, show ¬ i < n by omega, show i ≠ n by omega]
/-- Bruhat bijection between $B$-orbits on $\mathrm{Fl}_n(K^n)$ and $\mathfrak{S}_n$. -/
noncomputable def borelOrbitEquivPerm (K : Type*) [Field K] (n : ℕ) :
    MulAction.orbitRel.Quotient (TauCeti.upperTriangularGroup (Fin n) K)
        (CompleteFlag K n (Fin n → K)) ≃ Equiv.Perm (Fin n) :=
  (Equiv.ofBijective
    (fun w : Equiv.Perm (Fin n) ↦ (Quotient.mk'' (TauCeti.permutationGL (k := K) w •
      stdCompleteFlag K n) : MulAction.orbitRel.Quotient
      (TauCeti.upperTriangularGroup (Fin n) K) _))
    ⟨fun w₁ w₂ heq ↦ by
        obtain ⟨b, hb⟩ := Quotient.exact' heq; by_contra hne
        have h1 : TauCeti.permutationGL (k := K) w₁ • stdCompleteFlag K n ∈ bruhatCell K w₁ := by
          rw [bruhatCell_eq_borel_orbit]; exact MulAction.mem_orbit_self _
        have h2 : TauCeti.permutationGL (k := K) w₁ • stdCompleteFlag K n ∈ bruhatCell K w₂ := by
          rw [bruhatCell_eq_borel_orbit, ← hb]; exact ⟨b, rfl⟩
        exact Set.disjoint_left.1 (disjoint_bruhatCell_iff.2 hne) h1 h2,
      fun q ↦ Quotient.inductionOn' q fun F ↦ by
        obtain ⟨w, hw⟩ := Set.mem_iUnion.1 (show F ∈ ⋃ w : Equiv.Perm (Fin n), bruhatCell K w by
          rw [iUnion_bruhatCell_eq_univ]; trivial)
        rw [bruhatCell_eq_borel_orbit] at hw; obtain ⟨b, hb⟩ := MulAction.mem_orbit_iff.1 hw
        exact ⟨w, Quotient.sound' ⟨b⁻¹, by dsimp only; rw [← hb, inv_smul_smul]⟩⟩⟩).symm
/-- The number of $B$-orbits on $\mathrm{Fl}_n(K^n)$ equals $n!$. -/
theorem card_borelOrbit_eq_factorial (K : Type*) [Field K] (n : ℕ) :
    Nat.card (MulAction.orbitRel.Quotient (TauCeti.upperTriangularGroup (Fin n) K)
        (CompleteFlag K n (Fin n → K))) = n.factorial := by
  rw [Nat.card_congr (borelOrbitEquivPerm K n), Nat.card_eq_fintype_card, Fintype.card_perm,
    Fintype.card_fin]
/-- Identification of `stabOrbitCount K i` with `residualPILCount (m + 1) (i.val + 1)`. -/
theorem stabOrbitCount_eq_residualPILCount (K : Type*) [Field K] {m : ℕ} (i : Fin (m + 1)) :
    stabOrbitCount K i = residualPILCount (m + 1) (i.val + 1) := by
  rw [stabOrbitCount_def, card_stabOrbit_eq_card_residualListPartition, residualPILCount_def,
    show m + 1 - (i.val + 1) = m - i.val by omega]
/-- Identification of `topLeftBorelOrbitCount K m` with `|PIL(m + 1)|`. -/
theorem topLeftBorelOrbitCount_eq_card_listPartition (K : Type*) [Field K] (m : ℕ) :
    topLeftBorelOrbitCount K m =
      Fintype.card (ListPartition (Finset.univ : Finset (Fin (m + 1)))) :=
  card_topLeftBorelOrbit_eq_card_listPartition K m
/-- Identification of `shiftedCount K n i` with `|PIL_res(n, i)|` for all `n i : ℕ`. -/
theorem shiftedCount_eq_card_residualListPartition (K : Type*) [Field K] (n i : ℕ) :
    shiftedCount K n i =
      Fintype.card (ResidualListPartition (Finset.univ : Finset (Fin n)) i) := by
  rcases lt_trichotomy i n with hlt | rfl | hgt
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [shiftedCount_of_lt K hlt, stabOrbitCount_def, card_stabOrbit_eq_card_residualListPartition,
      show m - (⟨m.succ - i - 1, by omega⟩ : Fin m.succ).val = i by dsimp; omega]
  · rw [shiftedCount_self, card_borelOrbit_eq_factorial,
      ResidualListPartition.card_residualListPartition_fin, Nat.choose_self, Nat.sub_self,
      card_listPartition_fin_small.1, one_mul, mul_one]
  · rw [shiftedCount_of_gt K hgt, ResidualListPartition.card_residualListPartition_fin,
      Nat.choose_eq_zero_of_lt hgt, zero_mul, zero_mul]
/-- Composite bijection $G_\Delta \backslash (\mathrm{Fl}_n \times \mathrm{Fl}_n \times
\mathbb{P}^{n - 1}) \simeq \mathcal{I}_n$. -/
noncomputable def glDiagTripleOrbitEquivStrictPartialPerm (K : Type*) [Field K] (n : ℕ) :
    MulAction.orbitRel.Quotient (GL (Fin n) K) (CompleteFlag K n (Fin n → K) ×
      CompleteFlag K n (Fin n → K) × Projectivization K (Fin n → K)) ≃ StrictPartialPerm (Fin n) :=
  (glDiagTripleOrbitEquivBorelFlagProj K).trans (borelFlagProjOrbEquivStrictPartialPerm K n)
/-- Equation `\label{eq:bigcount}`: $|G_\Delta \backslash (\mathcal{B}_n \times \mathcal{B}_n
\times \mathbb{P}^{n - 1})| = \sum_{i \in \mathrm{Fin}\,n} |S_i \backslash \mathcal{B}_n|$. -/
theorem glDiagTripleOrbitCount_eq_sum_stabOrbitCount (K : Type*) [Field K] (n : ℕ) :
    glDiagTripleOrbitCount K n = ∑ i : Fin n, stabOrbitCount K i := by
  rw [glDiagTripleOrbitCount_def, ← Nat.card_congr (sigmaStabOrbitEquivGLDiagTripleOrbit K),
    Nat.card_congr (Equiv.sigmaCongrRight fun i ↦ (magyarStabOrbQuot K i).symm),
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [stabOrbitCount_def, card_stabOrb_eq_card_decoratedPermAt]
/-- Cardinality of $G_\Delta \backslash (\mathcal{B}_n \times \mathcal{B}_n \times
\mathbb{P}^{n - 1})$ equals $|\mathcal{I}_n|$. -/
theorem glDiagTripleOrbitCount_eq_card_strictPartialPerm (K : Type*) [Field K] (n : ℕ) :
    glDiagTripleOrbitCount K n = Fintype.card (StrictPartialPerm (Fin n)) := by
  rw [glDiagTripleOrbitCount_def, Nat.card_congr (glDiagTripleOrbitEquivStrictPartialPerm K n),
    Nat.card_eq_fintype_card]
/-- Proposition `\label{p:egfforSi}`: $[X^n] (X^i \exp(X / (1 - X))) =
|S_{n - i} \backslash \mathcal{B}_n| / n!$ in $\mathbb{C}\llbracket X \rrbracket$. -/
theorem coeff_egfforSi_geom (K : Type*) [Field K] (i n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X ^ i * (PowerSeries.exp ℂ).subst
        (PowerSeries.X * (PowerSeries.invOneSubPow ℂ 1 : PowerSeries ℂ))) =
      (shiftedCount K n i : ℂ) / (n.factorial : ℂ) := by
  rw [shiftedCount_eq_card_residualListPartition]
  exact coeff_X_pow_mul_exp_X_div_one_sub_X_complex i n
/-- Theorem `\label{thm:bigegf}`: for $n \ge 1$, $[X^n] ((\exp(X / (1 - X)) - X) / (1 - X)) =
|G_\Delta \backslash (\mathcal{B}_n \times \mathcal{B}_n \times \mathbb{P}^{n - 1})| / n!$. -/
theorem coeff_bigegf_geom (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n (((PowerSeries.exp ℂ).subst (PowerSeries.X *
        (PowerSeries.invOneSubPow ℂ 1 : PowerSeries ℂ)) - PowerSeries.X) *
        (PowerSeries.invOneSubPow ℂ 1 : PowerSeries ℂ)) =
      (glDiagTripleOrbitCount K n : ℂ) / (n.factorial : ℂ) := by
  rw [glDiagTripleOrbitCount_eq_card_strictPartialPerm]; exact coeff_bigegf_complex hn
/-- Proposition `\label{p:nextone}`:
$|S_i \backslash \mathcal{B}_{m + 2}| = (m + 2) \cdot |S_i \backslash \mathcal{B}_{m + 1}|$. -/
theorem stabOrbitCount_succ_eq_mul (K : Type*) [Field K] {m : ℕ} (i : Fin (m + 1)) :
    stabOrbitCount K i.castSucc = (m + 2) * stabOrbitCount K i := by
  rw [stabOrbitCount_eq_residualPILCount, stabOrbitCount_eq_residualPILCount, Fin.val_castSucc]
  exact residualPILCount_succ_eq_mul (Nat.succ_le_of_lt i.isLt)
/-- Corollary `\label{c:Sirecursion}`:
$|S_i \backslash \mathcal{B}_{m + 1}| =
((m + 1)! / (i.\mathrm{val} + 1)!) \cdot |B_i \backslash \mathcal{B}_{i + 1}|$. -/
theorem stabOrbitCount_eq_descFactorial_mul_topLeftBorel (K : Type*) [Field K] {m : ℕ}
    (i : Fin (m + 1)) : stabOrbitCount K i =
      ((m + 1).factorial / (i.val + 1).factorial) * topLeftBorelOrbitCount K i.val := by
  rw [stabOrbitCount_eq_residualPILCount, topLeftBorelOrbitCount_eq_card_listPartition]
  exact residualPILCount_eq_factorial_div_mul (Nat.succ_le_of_lt i.isLt)
/-- Example `\label{ex:formulatable}`: values of $|S_i \backslash \mathcal{B}_n|$ for
$1 \le n \le 6$. -/
theorem stabOrbitCount_triangle_rows (K : Type*) [Field K] :
    stabOrbitCount K (0 : Fin 1) = 1 ∧
      (stabOrbitCount K (0 : Fin 2) = 2 ∧ stabOrbitCount K (1 : Fin 2) = 3) ∧
      (stabOrbitCount K (0 : Fin 3) = 6 ∧ stabOrbitCount K (1 : Fin 3) = 9 ∧
        stabOrbitCount K (2 : Fin 3) = 13) ∧
      (stabOrbitCount K (0 : Fin 4) = 24 ∧ stabOrbitCount K (1 : Fin 4) = 36 ∧
        stabOrbitCount K (2 : Fin 4) = 52 ∧ stabOrbitCount K (3 : Fin 4) = 73) ∧
      (stabOrbitCount K (0 : Fin 5) = 120 ∧ stabOrbitCount K (1 : Fin 5) = 180 ∧
        stabOrbitCount K (2 : Fin 5) = 260 ∧ stabOrbitCount K (3 : Fin 5) = 365 ∧
        stabOrbitCount K (4 : Fin 5) = 501) ∧
      (stabOrbitCount K (0 : Fin 6) = 720 ∧ stabOrbitCount K (1 : Fin 6) = 1080 ∧
        stabOrbitCount K (2 : Fin 6) = 1560 ∧ stabOrbitCount K (3 : Fin 6) = 2190 ∧
        stabOrbitCount K (4 : Fin 6) = 3006 ∧ stabOrbitCount K (5 : Fin 6) = 4051) := by
  simp only [stabOrbitCount_eq_residualPILCount]; exact residualPILCount_triangle_rows
/-- Example `\label{ex:firstsix}`: first six values $1, 5, 28, 185, 1426, 12607$
(OEIS A070779). -/
theorem glDiagTripleOrbitCount_first_six (K : Type*) [Field K] :
    glDiagTripleOrbitCount K 1 = 1 ∧ glDiagTripleOrbitCount K 2 = 5 ∧
      glDiagTripleOrbitCount K 3 = 28 ∧ glDiagTripleOrbitCount K 4 = 185 ∧
      glDiagTripleOrbitCount K 5 = 1426 ∧ glDiagTripleOrbitCount K 6 = 12607 := by
  simp only [glDiagTripleOrbitCount_eq_card_strictPartialPerm]
  exact ⟨card_strictPartialPerm_fin_small.2.1, card_strictPartialPerm_fin_small.2.2.1,
    card_strictPartialPerm_fin_small.2.2.2.1, card_strictPartialPerm_fin_small.2.2.2.2.1,
    card_strictPartialPerm_fin_small.2.2.2.2.2.1, card_strictPartialPerm_fin_small.2.2.2.2.2.2⟩
end GeneratingFunctionsAndRecursions

end Papers.arxiv_2502_10912
