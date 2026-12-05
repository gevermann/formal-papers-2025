module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Aram Berendsohn, "Permutation
   patterns in streams", arXiv:2507.11291, https://arxiv.org/abs/2507.11291. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11291.Algo213
public import Papers.arxiv_2507_11291.LowerBoundsPerm
public import Papers.arxiv_2507_11291.MonotoneLarge

/-!
# One-Way Communication Complexity of Length-3 PPM, Section 6 Conjecture, and Witnesses

This module formalizes Section 5.3 Proposition `p:cc-ppm-easy` (`main.tex:1007`), the open
conjecture of Section 6 (`main.tex:1020`), and concrete non-degenerate witnesses for the core
definitions and problem families of Benjamin Aram Berendsohn, *Permutation patterns in streams*
(`arXiv:2507.11291`).

## Main results

* `proposition_cc_ppm_easy_le`: Proposition `p:cc-ppm-easy` (`main.tex:1007`), upper bound:
  one-way two-party $\pi\text{-}\mathrm{PPM}_n$ has communication complexity $\le 1$ bit whenever
  $|\pi| \le 3$.
* `proposition_cc_ppm_easy_eq`: Proposition `p:cc-ppm-easy` (`main.tex:1007`), exact value:
  one-way two-party $\pi\text{-}\mathrm{PPM}_n$ has communication complexity equal to $1$ bit
  whenever $2 \le |\pi| \le 3$ and $|\pi| \le n$.
* `minOneWayComm_eq_zero_of_lt`: boundary characterization for `## Formalization Notes`, proving
  that one-way two-party $\pi\text{-}\mathrm{PPM}_n$ requires $0$ bits whenever $|\pi| \le 1$ or
  $n < |\pi|$.
* `sizeThreeSpaceConjecture`: formal `Prop` statement of the Section 6 open conjecture
  (`main.tex:1020`), together with `sizeThreeSpaceConjecture_upper_half`.
-/

public section

namespace Papers.arxiv_2507_11291

/-! ### Section 5.3: One-way two-party communication complexity (Proposition `p:cc-ppm-easy`) -/

/-- Auxiliary: if `xs` is a sublist of `ys` and `ContainsPattern π xs`, then `ContainsPattern π ys`.
-/
private theorem containsPattern_of_sublist {k n : ℕ} {π : Equiv.Perm (Fin k)}
    {xs ys : List (Fin n)} (hsub : xs.Sublist ys) (hpat : ContainsPattern π xs) :
    ContainsPattern π ys := by
  have hmap : ∀ {l₁ l₂ : List (Fin n)}, l₁.Sublist l₂ →
      ∃ e : Fin l₁.length ↪o Fin l₂.length, ∀ i : Fin l₁.length, l₂[e i] = l₁[i] := by
    intro l₁ l₂ hs
    induction hs with
    | slnil =>
      exact ⟨OrderEmbedding.ofStrictMono (fun i ↦ i.elim0) (fun i ↦ i.elim0), fun i ↦ i.elim0⟩
    | @cons l₁ l₂ a _ ih =>
      rcases ih with ⟨e, he⟩
      let g : Fin l₁.length ↪o Fin (a :: l₂).length :=
        OrderEmbedding.ofStrictMono
          (fun i ↦ ⟨(e i).val + 1, Nat.succ_lt_succ (e i).isLt⟩)
          fun u v huv ↦ Fin.mk_lt_mk.mpr (Nat.succ_lt_succ (e.strictMono huv))
      exact ⟨g, fun i ↦ by
        change (a :: l₂)[(e i).val + 1]'(Nat.succ_lt_succ (e i).isLt) = l₁[i.val]'i.isLt
        rw [List.getElem_cons_succ]
        exact he i⟩
    | @cons_cons l₁ l₂ a _ ih =>
      rcases ih with ⟨e, he⟩
      let gFun : Fin (a :: l₁).length → Fin (a :: l₂).length := fun i ↦
        if hi : i.val = 0 then ⟨0, Nat.zero_lt_succ _⟩
        else ⟨(e ⟨i.val - 1, by
          have hlt : i.val < l₁.length + 1 := i.isLt
          omega⟩).val + 1, Nat.succ_lt_succ (e _).isLt⟩
      have hg : StrictMono gFun := by
        intro u v huv
        have huv' : u.val < v.val := huv
        by_cases hu : u.val = 0
        · have hv : v.val ≠ 0 := by omega
          simp only [gFun, hu, hv, ↓reduceDIte, Fin.lt_def]; omega
        · have hv : v.val ≠ 0 := by omega
          simp only [gFun, hu, hv, ↓reduceDIte, Fin.lt_def]
          have h1 := e.strictMono (show (⟨u.val - 1, by
            have := u.isLt; simp only [List.length_cons] at this; omega⟩ : Fin l₁.length) <
            ⟨v.val - 1, by
              have := v.isLt; simp only [List.length_cons] at this; omega⟩ by
                change u.val - 1 < v.val - 1; omega)
          have h2 : (e ⟨u.val - 1, _⟩).val < (e ⟨v.val - 1, _⟩).val := h1
          omega
      refine ⟨OrderEmbedding.ofStrictMono gFun hg, fun i ↦ ?_⟩
      change (a :: l₂)[(gFun i).val]'(gFun i).isLt = (a :: l₁)[i.val]'i.isLt
      by_cases hi : i.val = 0
      · simp only [gFun, hi, ↓reduceDIte, List.getElem_cons_zero]
      · simp only [gFun, hi, ↓reduceDIte, List.getElem_cons_succ]
        have hi' : ∃ j : ℕ, i.val = j + 1 := Nat.exists_eq_succ_of_ne_zero hi
        rcases hi' with ⟨j, hj⟩
        have hlen := i.isLt
        simp only [List.length_cons] at hlen
        have hstep : l₂[(e ⟨j, by omega⟩).val]'(e _).isLt = l₁[j]'(by omega) := he ⟨j, by omega⟩
        have h1 : (⟨i.val - 1, by omega⟩ : Fin l₁.length) = ⟨j, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have h2 : l₂[(e ⟨i.val - 1, by omega⟩).val]'(e _).isLt = l₁[j]'(by omega) := by
          simpa only [h1] using hstep
        exact h2.trans (by simp [hj])
  obtain ⟨e, he⟩ := hmap hsub
  rw [containsPattern_iff] at hpat ⊢
  rcases hpat with ⟨f, hf⟩
  refine ⟨f.trans e, fun i j ↦ ?_⟩
  change π i < π j ↔ ys[e (f i)] < ys[e (f j)]
  rw [he (f i), he (f j)]
  exact hf i j

/-- Auxiliary: if `x ∈ β`, then `α ++ [x]` is a sublist of `α ++ β`. -/
private theorem append_singleton_sublist_append {α : Type*} {xs ys : List α} {x : α}
    (hx : x ∈ ys) : (xs ++ [x]).Sublist (xs ++ ys) :=
  List.Sublist.append (List.Sublist.refl xs) (List.singleton_sublist.mpr hx)

/-- Auxiliary: if `x ∈ α`, then `x :: β` is a sublist of `α ++ β`. -/
private theorem cons_sublist_append {α : Type*} {xs ys : List α} {x : α}
    (hx : x ∈ xs) : (x :: ys).Sublist (xs ++ ys) := by
  have h1 : [x].Sublist xs := List.singleton_sublist.mpr hx
  simpa using List.Sublist.append h1 (List.Sublist.refl ys)

/-- Auxiliary: every `y : Fin n` occurs in an `IsPermStream n τ`. -/
private theorem isPermStream_mem {n : ℕ} {τ : List (Fin n)} (hperm : IsPermStream n τ)
    (y : Fin n) : y ∈ τ := by
  have hnd := isSeqStream_iff_nodup.mp hperm.isSeqStream
  have hcard : τ.toFinset.card = (Finset.univ : Finset (Fin n)).card := by
    rw [List.toFinset_card_of_nodup hnd, hperm.length_eq, Finset.card_univ, Fintype.card_fin]
  have heq : τ.toFinset = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hcard)
  exact List.mem_toFinset.mp (heq ▸ Finset.mem_univ y)

/-- Explicit 1-bit one-way protocol for `π-PPM_n` (`main.tex:1010-1013`). -/
private noncomputable def oneWayProto3 {k : ℕ} (n : ℕ) (π : Equiv.Perm (Fin k)) :
    OneWayProtocol (List (Fin n)) (List (Fin n)) 1 where
  msg α := fun _ ↦
    @decide (ContainsPattern π α ∨ ∃ x : Fin n, x ∉ α ∧ ContainsPattern π (α ++ [x]))
      (Classical.propDecidable _)
  dec m β :=
    @decide (m 0 = true ∨ ContainsPattern π β ∨
      ∃ x : Fin n, x ∉ β ∧ ContainsPattern π (x :: β))
      (Classical.propDecidable _)

/-- `oneWayProto3 n π` solves `π-PPM_n` for every pattern `π` of length `k ≤ 3`. -/
private theorem oneWayProto3_solves {k n : ℕ} (hk : k ≤ 3) (π : Equiv.Perm (Fin k)) :
    (oneWayProto3 n π).SolvesPPM π := by
  rw [OneWayProtocol.solvesPPM_iff]
  intro α β hperm
  have hnd := isSeqStream_iff_nodup.mp hperm.isSeqStream
  simp only [oneWayProto3, decide_eq_true_eq]
  constructor
  · rintro ((hα | ⟨x, hxα, hαx⟩) | hβ | ⟨x, hxβ, hxβp⟩)
    · exact containsPattern_of_sublist (List.sublist_append_left α β) hα
    · have hx_mem : x ∈ α ++ β := isPermStream_mem hperm x
      have hxβ : x ∈ β := (List.mem_append.mp hx_mem).resolve_left hxα
      exact containsPattern_of_sublist (append_singleton_sublist_append hxβ) hαx
    · exact containsPattern_of_sublist (List.sublist_append_right α β) hβ
    · have hx_mem : x ∈ α ++ β := isPermStream_mem hperm x
      have hxα : x ∈ α := (List.mem_append.mp hx_mem).resolve_right hxβ
      exact containsPattern_of_sublist (cons_sublist_append hxα) hxβp
  · intro hpat
    rw [containsPattern_iff] at hpat
    rcases hpat with ⟨f, hf⟩
    by_cases hall_α : ∀ i : Fin k, (f i).val < α.length
    · -- All `k` elements lie in `α`.
      left; left
      rw [containsPattern_iff]
      let g : Fin k ↪o Fin α.length :=
        OrderEmbedding.ofStrictMono (fun i ↦ ⟨(f i).val, hall_α i⟩) fun a b hab ↦ f.strictMono hab
      have hget : ∀ i : Fin k, α[g i] = (α ++ β)[f i] := fun i ↦ by
        change α[(f i).val]'(hall_α i) = (α ++ β)[(f i).val]'(f i).isLt
        exact (List.getElem_append_left (hall_α i)).symm
      exact ⟨g, fun a b ↦ by rw [hget a, hget b]; exact hf a b⟩
    · push Not at hall_α
      by_cases hall_β : ∀ i : Fin k, α.length ≤ (f i).val
      · -- All `k` elements lie in `β`.
        right; left
        rw [containsPattern_iff]
        let g : Fin k ↪o Fin β.length :=
          OrderEmbedding.ofStrictMono (fun i ↦ ⟨(f i).val - α.length, by
            have hlen := List.length_append (as := α) (bs := β)
            have := (f i).isLt; have := hall_β i; omega⟩)
            fun a b hab ↦ by
              have h1 : (f a).val < (f b).val := f.strictMono hab
              have := hall_β a
              change (f a).val - α.length < (f b).val - α.length; omega
        have hget : ∀ i : Fin k, β[g i] = (α ++ β)[f i] := fun i ↦ by
          change β[(f i).val - α.length]'(by
            have hlen := List.length_append (as := α) (bs := β)
            have := (f i).isLt; have := hall_β i; omega) = (α ++ β)[(f i).val]'(f i).isLt
          exact (List.getElem_append_right (hall_β i)).symm
        exact ⟨g, fun a b ↦ by rw [hget a, hget b]; exact hf a b⟩
      · push Not at hall_β
        rcases hall_α with ⟨iβ, hiβ⟩
        rcases hall_β with ⟨iα, hiα⟩
        have hk2 : 2 ≤ k := by
          have : iα ≠ iβ := fun heq ↦ by rw [heq] at hiα; omega
          by_contra hlt
          have : k = 0 ∨ k = 1 := by omega
          rcases this with rfl | rfl
          · exact iα.elim0
          · exact this (Subsingleton.elim iα iβ)
        have h0_in_α : (f ⟨0, by omega⟩).val < α.length :=
          lt_of_le_of_lt (f.monotone (Fin.le_def.mpr (Nat.zero_le _))) hiα
        have hlast_in_β : α.length ≤ (f ⟨k - 1, by omega⟩).val :=
          le_trans hiβ (f.monotone (Fin.le_def.mpr (by have := iβ.isLt; dsimp only; omega)))
        by_cases hmid : ∀ i : Fin k, i.val < k - 1 → (f i).val < α.length
        · left; right
          set lastIdx := (f ⟨k - 1, by omega⟩).val - α.length
          have hlast_lt : lastIdx < β.length := by
            have hlen := List.length_append (as := α) (bs := β)
            have := (f ⟨k - 1, by omega⟩).isLt; omega
          set x := β[lastIdx]'hlast_lt
          have hx_not_α : x ∉ α := fun hxα ↦
            (List.nodup_append.mp hnd).2.2 x hxα x (List.getElem_mem hlast_lt) rfl
          refine ⟨x, hx_not_α, ?_⟩
          rw [containsPattern_iff]
          let gFun : Fin k → Fin (α ++ [x]).length := fun i ↦
            if hi : i.val < k - 1 then ⟨(f i).val, by simp; have := hmid i hi; omega⟩
            else ⟨α.length, by simp⟩
          have hg : StrictMono gFun := by
            intro a b hab
            have hab' : a.val < b.val := hab
            by_cases ha : a.val < k - 1 <;> by_cases hb : b.val < k - 1
            · simp only [gFun, ha, hb, ↓reduceDIte]; exact f.strictMono hab
            · simp only [gFun, ha, hb, ↓reduceDIte, Fin.lt_def]; exact hmid a ha
            · omega
            · omega
          refine ⟨OrderEmbedding.ofStrictMono gFun hg, fun a b ↦ ?_⟩
          have hget : ∀ i : Fin k, (α ++ [x])[gFun i] = (α ++ β)[f i] := by
            intro i
            by_cases hi : i.val < k - 1
            · simp only [Fin.getElem_fin, gFun, hi, ↓reduceDIte]
              rw [List.getElem_append_left (hmid i hi), List.getElem_append_left (hmid i hi)]
            · have hi_eq : i = ⟨k - 1, by omega⟩ := Fin.ext (by have := i.isLt; dsimp only; omega)
              simp only [Fin.getElem_fin, gFun, hi, ↓reduceDIte, List.getElem_append_right le_rfl,
                Nat.sub_self, List.getElem_cons_zero]
              rw [hi_eq, List.getElem_append_right hlast_in_β]
          change π a < π b ↔ (α ++ [x])[gFun a] < (α ++ [x])[gFun b]
          rw [hget a, hget b]; exact hf a b
        · push Not at hmid
          rcases hmid with ⟨im, him_lt, him_ge⟩
          have him_pos : 1 ≤ im.val := by
            by_contra h0
            have : im = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [this] at him_ge; omega
          have hge1_β : ∀ i : Fin k, 1 ≤ i.val → α.length ≤ (f i).val := fun i hi ↦ by
            have hk3 : k = 3 := by omega
            have him_eq : im.val = 1 := by omega
            have hle : im ≤ i := Fin.le_def.mpr (by omega)
            exact le_trans him_ge (f.monotone hle)
          right; right
          set x := α[(f ⟨0, by omega⟩).val]'h0_in_α
          have hx_not_β : x ∉ β := fun hxβ ↦
            (List.nodup_append.mp hnd).2.2 x (List.getElem_mem h0_in_α) x hxβ rfl
          refine ⟨x, hx_not_β, ?_⟩
          rw [containsPattern_iff]
          let gFun : Fin k → Fin (x :: β).length := fun i ↦
            if hi : i.val = 0 then ⟨0, by simp⟩
            else ⟨(f i).val - α.length + 1, by
              have hlen := List.length_append (as := α) (bs := β)
              have := (f i).isLt
              have := hge1_β i (by omega); simp; omega⟩
          have hg : StrictMono gFun := by
            intro a b hab
            have hab' : a.val < b.val := hab
            by_cases ha : a.val = 0
            · have hb : b.val ≠ 0 := by omega
              simp only [gFun, ha, hb, ↓reduceDIte, Fin.lt_def]; omega
            · have hb : b.val ≠ 0 := by omega
              simp only [gFun, ha, hb, ↓reduceDIte, Fin.lt_def]
              have h1 : (f a).val < (f b).val := f.strictMono hab
              have h2 := hge1_β a (by omega)
              omega
          refine ⟨OrderEmbedding.ofStrictMono gFun hg, fun a b ↦ ?_⟩
          have hget : ∀ i : Fin k, (x :: β)[gFun i] = (α ++ β)[f i] := by
            intro i
            by_cases hi : i.val = 0
            · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi
              simp only [Fin.getElem_fin, gFun, hi, ↓reduceDIte, List.getElem_cons_zero]
              rw [hi_eq, List.getElem_append_left h0_in_α]
            · simp only [Fin.getElem_fin, gFun, hi, ↓reduceDIte, List.getElem_cons_succ]
              rw [List.getElem_append_right (hge1_β i (by omega))]
          change π a < π b ↔ (x :: β)[gFun a] < (x :: β)[gFun b]
          rw [hget a, hget b]; exact hf a b

/-- Proposition `p:cc-ppm-easy` (`main.tex:1007`), upper bound: one-way two-party
$\pi\text{-}\mathrm{PPM}_n$ is solvable using at most $1$ bit of communication whenever
$|\pi| \le 3$. -/
theorem proposition_cc_ppm_easy_le {k n : ℕ} (hk : k ≤ 3) (π : Equiv.Perm (Fin k)) :
    minOneWayComm π n ≤ 1 :=
  minOneWayComm_le_of_exists ⟨oneWayProto3 n π, oneWayProto3_solves hk π⟩

/-- Every pattern `π : Equiv.Perm (Fin k)` with `2 ≤ k ≤ n` admits both a yes-instance and a
no-instance in `ppmProblem π n`. -/
private theorem exists_yes_and_no_ppm {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    (π : Equiv.Perm (Fin k)) :
    (∃ τ : List (Fin n), IsPermStream n τ ∧ ContainsPattern π τ) ∧
    (∃ τ : List (Fin n), IsPermStream n τ ∧ ¬ ContainsPattern π τ) := by
  constructor
  · -- Yes-instance: put `π` in the first `k` positions, identity on `[k, n)`.
    let f : Fin n → Fin n := fun i ↦
      if hi : i.val < k then ⟨(π ⟨i.val, hi⟩).val, by have := (π ⟨i.val, hi⟩).isLt; omega⟩
      else i
    have hf_inj : Function.Injective f := by
      intro a b hab
      by_cases ha : a.val < k <;> by_cases hb : b.val < k
      · simp only [f, ha, hb, ↓reduceDIte] at hab
        have hval : (π ⟨a.val, ha⟩).val = (π ⟨b.val, hb⟩).val := by
          simpa using congrArg Fin.val hab
        have heq : (⟨a.val, ha⟩ : Fin k) = ⟨b.val, hb⟩ := π.injective (Fin.ext hval)
        exact Fin.ext (by simpa using congrArg Fin.val heq)
      · simp only [f, ha, hb, ↓reduceDIte] at hab
        have hval : (π ⟨a.val, ha⟩).val = b.val := by simpa using congrArg Fin.val hab
        have := (π ⟨a.val, ha⟩).isLt; omega
      · simp only [f, ha, hb, ↓reduceDIte] at hab
        have hval : a.val = (π ⟨b.val, hb⟩).val := by simpa using congrArg Fin.val hab
        have := (π ⟨b.val, hb⟩).isLt; omega
      · simp only [f, ha, hb, ↓reduceDIte] at hab; exact hab
    let τ := (List.finRange n).map f
    have hperm : IsPermStream n τ := by
      rw [isPermStream_iff_nodup_length]
      exact ⟨(List.nodup_finRange n).map hf_inj, by simp [τ]⟩
    refine ⟨τ, hperm, ?_⟩
    rw [containsPattern_iff]
    let e : Fin k ↪o Fin τ.length :=
      OrderEmbedding.ofStrictMono (fun i ↦ ⟨i.val, by simp [τ]; omega⟩)
        fun a b hab ↦ Fin.mk_lt_mk.mpr hab
    have hget : ∀ c : Fin k, τ[e c] = ⟨(π c).val, by have := (π c).isLt; omega⟩ := by
      intro c
      change τ[c.val]'(by simp [τ]; omega) = ⟨(π c).val, by have := (π c).isLt; omega⟩
      simp only [τ, List.getElem_map, List.getElem_finRange, f, Fin.val_cast, c.isLt, ↓reduceDIte]
    refine ⟨e, fun a b ↦ ?_⟩
    rw [hget a, hget b]
    rfl
  · -- No-instance: `List.finRange n` if `π ≠ 1`, else `(List.finRange n).reverse`.
    by_cases h1 : π = 1
    · subst h1
      refine ⟨(List.finRange n).reverse, ?_, ?_⟩
      · rw [isPermStream_iff_nodup_length]
        exact ⟨List.nodup_reverse.mpr (List.nodup_finRange n), by simp⟩
      · rw [containsPattern_iff]
        rintro ⟨e, he⟩
        have h01 : (⟨0, by omega⟩ : Fin k) < ⟨1, by omega⟩ := Fin.mk_lt_mk.mpr (by decide)
        have hlt := (he ⟨0, by omega⟩ ⟨1, by omega⟩).mp h01
        have he_lt : (e ⟨0, by omega⟩).val < (e ⟨1, by omega⟩).val := e.strictMono h01
        simp only [Fin.getElem_fin, List.getElem_reverse, List.getElem_finRange,
          List.length_finRange, Fin.lt_def, Fin.val_cast] at hlt
        have hlt0 := (e ⟨0, by omega⟩).isLt
        have hlt1 := (e ⟨1, by omega⟩).isLt
        simp only [List.length_reverse, List.length_finRange] at hlt0 hlt1
        omega
    · refine ⟨List.finRange n, ?_, ?_⟩
      · rw [isPermStream_iff_nodup_length]
        exact ⟨List.nodup_finRange n, by simp⟩
      · rw [containsPattern_iff]
        rintro ⟨e, he⟩
        -- Since `π ≠ 1`, there exist `a < b` with `π b < π a`.
        have hinv : ∃ a b : Fin k, a < b ∧ π b < π a := by
          by_contra hall
          push Not at hall
          have hst : StrictMono π := fun a b hab ↦
            lt_of_le_of_ne (hall a b hab) (fun heq ↦ ne_of_lt hab (π.injective heq))
          apply h1
          exact (isMonotone_eq_iff π).mp ((isMonotone_iff π).mpr (Or.inl hst)) |>.resolve_right
            fun hrev ↦ by
              have h01 : (⟨0, by omega⟩ : Fin k) < ⟨1, by omega⟩ := Fin.mk_lt_mk.mpr (by decide)
              have hlt := hst h01
              rw [hrev] at hlt
              simp only [Fin.revPerm_apply, Fin.lt_def, Fin.val_rev] at hlt
              omega
        rcases hinv with ⟨a, b, hab, hba⟩
        have hlt := (he b a).mp hba
        have he_lt : (e a).val < (e b).val := e.strictMono hab
        simp only [Fin.getElem_fin, List.getElem_finRange, Fin.lt_def, Fin.val_cast] at hlt
        omega

/-- Proposition `p:cc-ppm-easy` (`main.tex:1007`), exact characterization: for every pattern $\pi$
with $2 \le |\pi| \le 3$ and every $n \ge |\pi|$, the one-way two-party communication complexity
of $\pi\text{-}\mathrm{PPM}_n$ is exactly $1$ bit. -/
theorem proposition_cc_ppm_easy_eq {k n : ℕ} (hk2 : 2 ≤ k) (hk3 : k ≤ 3) (hkn : k ≤ n)
    (π : Equiv.Perm (Fin k)) :
    minOneWayComm π n = 1 := by
  apply le_antisymm (proposition_cc_ppm_easy_le hk3 π)
  rw [le_minOneWayComm_iff]
  intro b P hP
  by_contra hlt
  have hb_lt : b < 1 := by exact_mod_cast not_le.mp hlt
  have hb0 : b = 0 := by omega
  subst hb0
  rw [OneWayProtocol.solvesPPM_iff] at hP
  obtain ⟨⟨τ₁, hperm₁, hyes⟩, ⟨τ₂, hperm₂, hno⟩⟩ := exists_yes_and_no_ppm hk2 hkn π
  have h1 := hP τ₁ [] (by simpa using hperm₁)
  have h2 := hP τ₂ [] (by simpa using hperm₂)
  have hmsg : P.msg τ₁ = P.msg τ₂ := funext fun i ↦ i.elim0
  rw [hmsg] at h1
  simp only [List.append_nil] at h1 h2
  exact hno (h2.mp (h1.mpr hyes))

/-- Boundary characterization for `## Formalization Notes`: whenever $|\pi| \le 1$ or $n < |\pi|$,
the one-way two-party communication complexity of $\pi\text{-}\mathrm{PPM}_n$ is $0$ bits (because
the predicate $\text{ContainsPattern}\;\pi\;\tau$ is constant on all permutations of length $n$).
-/
theorem minOneWayComm_eq_zero_of_lt {k n : ℕ} (π : Equiv.Perm (Fin k)) (h : k ≤ 1 ∨ n < k) :
    minOneWayComm π n = 0 := by
  apply le_antisymm _ bot_le
  refine minOneWayComm_le_of_exists ?_
  by_cases hlt : n < k
  · refine ⟨⟨fun _ i ↦ i.elim0, fun _ _ ↦ false⟩, ?_⟩
    rw [OneWayProtocol.solvesPPM_iff]
    intro α β hperm
    simp only [Bool.false_eq_true, false_iff]
    intro hpat
    have h1 := length_ge_of_containsPattern hpat
    have h2 := hperm.length_eq
    omega
  · have hk1 : k ≤ 1 := by omega
    refine ⟨⟨fun _ i ↦ i.elim0, fun _ _ ↦ true⟩, ?_⟩
    rw [OneWayProtocol.solvesPPM_iff]
    intro α β hperm
    simp only [true_iff]
    rw [containsPattern_iff]
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact ⟨OrderEmbedding.ofStrictMono (fun i ↦ i.elim0) (fun i ↦ i.elim0), fun i ↦ i.elim0⟩
    · have hk_eq : k = 1 := by omega
      subst hk_eq
      have hlen : 0 < (α ++ β).length := by rw [hperm.length_eq]; omega
      let e : Fin 1 ↪o Fin (α ++ β).length :=
        OrderEmbedding.ofStrictMono (fun _ ↦ ⟨0, hlen⟩) fun a b hab ↦
          absurd (Subsingleton.elim a b) (ne_of_lt hab)
      refine ⟨e, fun a b ↦ ?_⟩
      have heq : a = b := Subsingleton.elim a b
      subst heq
      exact ⟨fun h0 ↦ absurd h0 (lt_irrefl _), fun h0 ↦ absurd h0 (lt_irrefl _)⟩

/-! ### Section 6: Open conjecture (`main.tex:1020`) -/

/-- Open Conjecture of Section 6 (`main.tex:1020`): for every non-monotone length-3 pattern
$\pi \in \{312, 132, 213, 231\}$, the 1-pass space complexity of $\pi\text{-}\mathrm{PPM}_n$ is
$\widetilde{\Theta}(\sqrt{n})$ (both $O(\sqrt{n} \log^c n)$ and $\Omega(\sqrt{n} / \log^c n)$
for some polylogarithmic factors). Stated strictly as a `Prop` definition (never an axiom). -/
def sizeThreeSpaceConjecture : Prop :=
  ∀ π : Equiv.Perm (Fin 3), ¬ IsMonotone π →
    (∃ C c N : ℕ, ∀ n ≥ N,
      SolvableInSpace (ppmProblem π n) 1 (C * Nat.sqrt n * (Nat.clog 2 n) ^ c)) ∧
    (∃ C c N : ℕ, 0 < C ∧ ∀ n ≥ N, ∀ b : ℕ,
      SolvableInSpace (ppmProblem π n) 1 b →
        Nat.sqrt n ≤ C * b * (Nat.clog 2 n) ^ c)

/-- The upper-bound half of `sizeThreeSpaceConjecture` holds unconditionally by Theorem
`p:ub-non-mon-3` (`theorem_ub_non_mon_3`). -/
theorem sizeThreeSpaceConjecture_upper_half {π : Equiv.Perm (Fin 3)} (hnm : ¬ IsMonotone π) :
    ∃ C c N : ℕ, ∀ n ≥ N,
      SolvableInSpace (ppmProblem π n) 1 (C * Nat.sqrt n * (Nat.clog 2 n) ^ c) :=
  ⟨29, 1, 0, fun n _ ↦ by simpa only [pow_one] using (theorem_ub_non_mon_3 hnm n).2.2⟩

/-! ### Concrete non-degenerate joint-hypothesis non-vacuity witnesses -/

/-- Non-vacuity witness: `[2, 0, 1, 3]` is a permutation of `Fin 4` containing `pat312`, while
`[0, 1, 2, 3]` is a permutation of `Fin 4` avoiding `pat312`. -/
theorem witness_ppm_pat312_four :
    IsPermStream 4 ([2, 0, 1, 3] : List (Fin 4)) ∧
    ContainsPattern pat312 ([2, 0, 1, 3] : List (Fin 4)) ∧
    IsPermStream 4 ([0, 1, 2, 3] : List (Fin 4)) ∧
    ¬ ContainsPattern pat312 ([0, 1, 2, 3] : List (Fin 4)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isPermStream_iff_nodup_length]; decide
  · rw [containsPattern_iff]
    let e : Fin 3 ↪o Fin ([2, 0, 1, 3] : List (Fin 4)).length :=
      OrderEmbedding.ofStrictMono (fun i ↦ ⟨i.val, by have := i.isLt; simp; omega⟩)
        fun a b hab ↦ hab
    refine ⟨e, fun a b ↦ ?_⟩
    fin_cases a <;> fin_cases b <;> decide
  · rw [isPermStream_iff_nodup_length]; decide
  · rw [containsPattern_iff]
    rintro ⟨e, he⟩
    have h10 := (he 1 0).mp (by decide : pat312 1 < pat312 0)
    have h01 : (e 0).val < (e 1).val := e.strictMono (by decide : (0 : Fin 3) < 1)
    have hget : ∀ idx : Fin ([0, 1, 2, 3] : List (Fin 4)).length,
        (([0, 1, 2, 3] : List (Fin 4))[idx]).val = idx.val := by
      intro idx; fin_cases idx <;> rfl
    have h10' : (([0, 1, 2, 3] : List (Fin 4))[e 1]).val <
        (([0, 1, 2, 3] : List (Fin 4))[e 0]).val := h10
    rw [hget (e 1), hget (e 0)] at h10'
    omega

/-- Non-vacuity witness: `[1, 0, 2, 3]` is a permutation of `Fin 4` containing `pat213`, while
`[3, 2, 1, 0]` is a permutation of `Fin 4` avoiding `pat213`. -/
theorem witness_ppm_pat213_four :
    IsPermStream 4 ([1, 0, 2, 3] : List (Fin 4)) ∧
    ContainsPattern pat213 ([1, 0, 2, 3] : List (Fin 4)) ∧
    IsPermStream 4 ([3, 2, 1, 0] : List (Fin 4)) ∧
    ¬ ContainsPattern pat213 ([3, 2, 1, 0] : List (Fin 4)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isPermStream_iff_nodup_length]; decide
  · rw [containsPattern_iff]
    let e : Fin 3 ↪o Fin ([1, 0, 2, 3] : List (Fin 4)).length :=
      OrderEmbedding.ofStrictMono (fun i ↦ ⟨i.val, by have := i.isLt; simp; omega⟩)
        fun a b hab ↦ hab
    refine ⟨e, fun a b ↦ ?_⟩
    fin_cases a <;> fin_cases b <;> decide
  · rw [isPermStream_iff_nodup_length]; decide
  · rw [containsPattern_iff]
    rintro ⟨e, he⟩
    have h02 := (he 0 2).mp (by decide : pat213 0 < pat213 2)
    have h02_i : (e 0).val < (e 2).val := e.strictMono (by decide : (0 : Fin 3) < 2)
    have hget : ∀ idx : Fin ([3, 2, 1, 0] : List (Fin 4)).length,
        (([3, 2, 1, 0] : List (Fin 4))[idx]).val = 3 - idx.val := by
      intro idx; fin_cases idx <;> rfl
    have h02' : (([3, 2, 1, 0] : List (Fin 4))[e 0]).val <
        (([3, 2, 1, 0] : List (Fin 4))[e 2]).val := h02
    rw [hget (e 0), hget (e 2)] at h02'
    have hlt2 := (e 2).isLt
    simp only [List.length_cons, List.length_nil] at hlt2
    omega

/-- Non-vacuity witness: `pat4312` is a concrete 1-step extension of `pat312`, and
`minOneWayComm pat312 4 = 1`. -/
theorem witness_oneStepExt_and_oneWay :
    IsOneStepExt pat312 pat4312 ∧ minOneWayComm pat312 4 = 1 := by
  refine ⟨?_, proposition_cc_ppm_easy_eq (by decide) (by decide) (by decide) pat312⟩
  rw [isOneStepExt_iff]
  exact Or.inr fun i j ↦ by fin_cases i <;> fin_cases j <;> decide

end Papers.arxiv_2507_11291
