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

public import Papers.arxiv_2507_11291.Reductions
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Monotone Pattern Upper Bound and Davenport–Schinzel Lower Bound

This module formalizes the monotone upper bound (`main.tex:341`) and Lemma `p:lb-mon2`
(`main.tex:436`) of Benjamin Aram Berendsohn, *Permutation patterns in streams*
(`arXiv:2507.11291`).

## Main results

* `solvableInSpace_monotone_ppm`, `solvableInSpace_monotone_seqPpm`, and the boundary
  counterexample `not_solvableInSpace_seqPpm_one_one`: the patience-sorting / LIS upper bound
  (`main.tex:341`), solving monotone $\pi\text{-}\mathrm{PPM}_n$ (all $k, n$) and
  $\pi\text{-}\mathrm{SequencePPM}_n$ (all $(k, n) \neq (1, 1)$) in $k \lceil \log_2 n \rceil$ bits.
* `davenport_schinzel_order_two_bound`, `monotone_lb_ge_two`: Lemma `p:lb-mon2` (`main.tex:436`),
  proving $\Omega(\log n)$ space for all monotone patterns of length $k \ge 2$ via a
  self-contained Davenport–Schinzel order-2 bound.
-/

public section

namespace Papers.arxiv_2507_11291

open Cslib Cslib.Streaming

/-! ### Upper bound for monotone patterns (Lemma, `main.tex:341`) -/

/-- Predicate `HasIncSubseq τ m y`: `τ` contains a strictly increasing subsequence of length `m`
whose last element is `≤ y` (vacuously true when `m = 0`). -/
private def HasIncSubseq {n : ℕ} (τ : List (Fin n)) (m : ℕ) (y : Fin n) : Prop :=
  match m with
  | 0 => True
  | m' + 1 =>
    ∃ f : Fin (m' + 1) ↪o Fin τ.length,
      StrictMono (fun i ↦ τ[f i]) ∧ τ[f (Fin.last m')] ≤ y

private theorem hasIncSubseq_nil {n m : ℕ} (hm : 1 ≤ m) (y : Fin n) :
    ¬ HasIncSubseq ([] : List (Fin n)) m y := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rintro ⟨f, -, -⟩
  exact Fin.elim0 (f 0)

private theorem hasIncSubseq_snoc_iff {n m : ℕ} (hm : 1 ≤ m) (τ : List (Fin n)) (v y : Fin n) :
    HasIncSubseq (τ ++ [v]) m y ↔
      HasIncSubseq τ m y ∨ (v ≤ y ∧ (m = 1 ∨ ∃ z : Fin n, z < v ∧ HasIncSubseq τ (m - 1) z)) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  constructor
  · rintro ⟨f, hst, hlast⟩
    by_cases hfl : (f (Fin.last m')).val < τ.length
    · left
      have hall : ∀ i : Fin (m' + 1), (f i).val < τ.length := fun i ↦
        lt_of_le_of_lt (f.monotone (Fin.le_last i)) hfl
      let g : Fin (m' + 1) ↪o Fin τ.length :=
        OrderEmbedding.ofStrictMono (fun i ↦ ⟨(f i).val, hall i⟩) fun a b hab ↦ f.strictMono hab
      have hg : ∀ i, g i = ⟨(f i).val, hall i⟩ := fun _ ↦ rfl
      refine ⟨g, fun a b hab ↦ ?_, ?_⟩
      · have h := hst hab
        dsimp only at h
        simp only [Fin.getElem_fin] at h ⊢
        simp only [hg]
        rw [List.getElem_append_left (hall a), List.getElem_append_left (hall b)] at h
        exact h
      · simp only [Fin.getElem_fin] at hlast ⊢
        simp only [hg]
        rw [List.getElem_append_left (hall (Fin.last m'))] at hlast
        exact hlast
    · right
      have hlen : (τ ++ [v]).length = τ.length + 1 := by simp
      have hfeq : (f (Fin.last m')).val = τ.length := by
        have := (f (Fin.last m')).isLt
        omega
      have hvle : v ≤ y := by
        simpa [Fin.getElem_fin, hfeq, List.getElem_append_right le_rfl] using hlast
      refine ⟨hvle, ?_⟩
      cases m' with
      | zero => exact Or.inl rfl
      | succ m'' =>
        right
        have hall : ∀ i : Fin (m'' + 1), (f i.castSucc).val < τ.length := fun i ↦ by
          have hlt : f i.castSucc < f (Fin.last (m'' + 1)) :=
            f.strictMono (Fin.castSucc_lt_last i)
          have : (f i.castSucc).val < (f (Fin.last (m'' + 1))).val := hlt
          omega
        let g : Fin (m'' + 1) ↪o Fin τ.length :=
          OrderEmbedding.ofStrictMono (fun i ↦ ⟨(f i.castSucc).val, hall i⟩) fun a b hab ↦
            f.strictMono (Fin.castSucc_lt_castSucc_iff.mpr hab)
        have hg : ∀ i, g i = ⟨(f i.castSucc).val, hall i⟩ := fun _ ↦ rfl
        refine ⟨τ[g (Fin.last m'')], ?_, g, fun a b hab ↦ ?_, le_rfl⟩
        · have hlt := hst (Fin.castSucc_lt_last (Fin.last m''))
          dsimp only at hlt
          simp only [Fin.getElem_fin] at hlt ⊢
          simp only [hg]
          rw [List.getElem_append_left (hall (Fin.last m''))] at hlt
          simpa [hfeq, List.getElem_append_right le_rfl] using hlt
        · have h := hst (Fin.castSucc_lt_castSucc_iff.mpr hab)
          dsimp only at h
          simp only [Fin.getElem_fin] at h ⊢
          simp only [hg]
          rw [List.getElem_append_left (hall a), List.getElem_append_left (hall b)] at h
          exact h
  · rintro (⟨f, hst, hlast⟩ | ⟨hvle, hm1 | ⟨z, hzv, hz⟩⟩)
    · let g : Fin (m' + 1) ↪o Fin (τ ++ [v]).length :=
        OrderEmbedding.ofStrictMono (fun i ↦ ⟨(f i).val, by simp⟩) fun a b hab ↦
          f.strictMono hab
      have hg : ∀ i, g i = ⟨(f i).val, by simp⟩ := fun _ ↦ rfl
      refine ⟨g, fun a b hab ↦ ?_, ?_⟩
      · simp only [Fin.getElem_fin, hg]
        rw [List.getElem_append_left (f a).isLt, List.getElem_append_left (f b).isLt]
        exact hst hab
      · simp only [Fin.getElem_fin, hg]
        rw [List.getElem_append_left (f (Fin.last m')).isLt]
        exact hlast
    · have hm0 : m' = 0 := by omega
      subst hm0
      let g : Fin 1 ↪o Fin (τ ++ [v]).length :=
        OrderEmbedding.ofStrictMono (fun _ ↦ ⟨τ.length, by simp⟩) fun a b hab ↦ by
          fin_cases a; fin_cases b; exact absurd hab (lt_irrefl _)
      have hg : ∀ i, g i = ⟨τ.length, by simp⟩ := fun _ ↦ rfl
      refine ⟨g, fun a b hab ↦ by fin_cases a; fin_cases b; exact absurd hab (lt_irrefl _), ?_⟩
      simp only [Fin.getElem_fin, hg]
      simpa [List.getElem_append_right le_rfl] using hvle
    · cases m' with
      | zero =>
        let g : Fin 1 ↪o Fin (τ ++ [v]).length :=
          OrderEmbedding.ofStrictMono (fun _ ↦ ⟨τ.length, by simp⟩) fun a b hab ↦ by
            fin_cases a; fin_cases b; exact absurd hab (lt_irrefl _)
        have hg : ∀ i, g i = ⟨τ.length, by simp⟩ := fun _ ↦ rfl
        refine ⟨g, fun a b hab ↦ by fin_cases a; fin_cases b; exact absurd hab (lt_irrefl _), ?_⟩
        simp only [Fin.getElem_fin, hg]
        simpa [List.getElem_append_right le_rfl] using hvle
      | succ m'' =>
        rcases hz with ⟨f, hst, hlast⟩
        let gFun : Fin (m'' + 2) → Fin (τ ++ [v]).length := fun i ↦
          if hi : i.val < m'' + 1 then ⟨(f ⟨i.val, hi⟩).val, by simp⟩
          else ⟨τ.length, by simp⟩
        have hg_strict : StrictMono gFun := by
          intro a b hab
          by_cases ha : a.val < m'' + 1 <;> by_cases hb : b.val < m'' + 1
          · simp only [gFun, ha, hb, ↓reduceDIte]
            exact f.strictMono hab
          · simp only [gFun, ha, hb, ↓reduceDIte]
            exact (f ⟨a.val, ha⟩).isLt
          · omega
          · omega
        let g : Fin (m'' + 2) ↪o Fin (τ ++ [v]).length := OrderEmbedding.ofStrictMono gFun hg_strict
        have hg : ∀ i, g i = gFun i := fun _ ↦ rfl
        refine ⟨g, fun a b hab ↦ ?_, ?_⟩
        · by_cases ha : a.val < m'' + 1 <;> by_cases hb : b.val < m'' + 1
          · simp only [Fin.getElem_fin, hg, gFun, ha, hb, ↓reduceDIte,
              List.getElem_append_left (f _).isLt]
            exact hst hab
          · simp only [Fin.getElem_fin, hg, gFun, ha, hb, ↓reduceDIte,
              List.getElem_append_left (f _).isLt, List.getElem_append_right le_rfl,
              Nat.sub_self, List.getElem_cons_zero]
            have hle : τ[f ⟨a.val, ha⟩] ≤ τ[f (Fin.last m'')] :=
              hst.monotone (Fin.le_last _)
            exact lt_of_le_of_lt (hle.trans hlast) hzv
          · omega
          · omega
        · simp only [Fin.getElem_fin, hg, gFun, Fin.val_last, lt_self_iff_false, ↓reduceDIte,
            List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
          exact hvle

/-- Patience-sorting / LIS streaming algorithm for detecting the increasing pattern `1 2 ... k`
in `Fin n` streams, using state space `Option { s : Finset (Fin n) // s.card < k }`. -/
private def lisAlg (n k : ℕ) (hk : 1 ≤ k) :
    Algorithm (Option { s : Finset (Fin n) // s.card < k }) (Fin n) Bool where
  init := some ⟨∅, by simpa using Nat.lt_of_lt_of_le Nat.zero_lt_one hk⟩
  update st v :=
    match st with
    | none => none
    | some ⟨s, hs⟩ =>
      let above := s.filter (fun x ↦ v ≤ x)
      if hne : above.Nonempty then
        let m₀ := above.min' hne
        have hm₀ : m₀ ∈ s := (Finset.mem_filter.mp (Finset.min'_mem above hne)).1
        have hcard : (insert v (s.erase m₀)).card < k := by
          have hle : (insert v (s.erase m₀)).card ≤ (s.erase m₀).card + 1 :=
            Finset.card_insert_le _ _
          have her : (s.erase m₀).card + 1 = s.card := Finset.card_erase_add_one hm₀
          omega
        some ⟨insert v (s.erase m₀), hcard⟩
      else if hfull : s.card + 1 < k then
        some ⟨insert v s, by
          have hle : (insert v s).card ≤ s.card + 1 := Finset.card_insert_le _ _
          omega⟩
      else none
  output st := st.isNone

private theorem lisAlg_invariant {n k : ℕ} (hk : 1 ≤ k) (τ : List (Fin n)) :
    match (lisAlg n k hk).state τ with
    | none => ContainsPattern (1 : Equiv.Perm (Fin k)) τ
    | some ⟨s, _⟩ =>
        ¬ ContainsPattern (1 : Equiv.Perm (Fin k)) τ ∧
        ∀ m : ℕ, 1 ≤ m → m ≤ k → ∀ y : Fin n,
          HasIncSubseq τ m y ↔ m ≤ (s.filter (· ≤ y)).card := by
  induction τ using List.reverseRecOn with
  | nil =>
    change ¬ ContainsPattern (1 : Equiv.Perm (Fin k)) [] ∧ _
    refine ⟨fun h ↦ by have := length_ge_of_containsPattern h; simp at this; omega, ?_⟩
    intro m hm _ y
    simp [hasIncSubseq_nil hm y]
    omega
  | append_singleton τ v ih =>
    rw [Algorithm.state_append, Algorithm.stateFrom_cons, Algorithm.stateFrom_nil]
    cases hst : (lisAlg n k hk).state τ with
    | none =>
      rw [hst] at ih
      simp only [lisAlg]
      rw [containsPattern_iff] at ih ⊢
      rcases ih with ⟨f, hf⟩
      let g : Fin k ↪o Fin (τ ++ [v]).length :=
        OrderEmbedding.ofStrictMono (fun i ↦ ⟨(f i).val, by simp⟩) fun a b hab ↦
          f.strictMono hab
      have hg : ∀ i, g i = ⟨(f i).val, by simp⟩ := fun _ ↦ rfl
      refine ⟨g, fun i j ↦ ?_⟩
      simp only [Fin.getElem_fin, hg]
      rw [List.getElem_append_left (f i).isLt, List.getElem_append_left (f j).isLt]
      exact hf i j
    | some sSub =>
      rcases sSub with ⟨s, hs⟩
      rw [hst] at ih
      rcases ih with ⟨hno, hinv⟩
      have hbelow : ∀ m : ℕ, 1 ≤ m → m ≤ k →
          ((m = 1 ∨ ∃ z : Fin n, z < v ∧ HasIncSubseq τ (m - 1) z) ↔
            m ≤ (s.filter (· < v)).card + 1) := by
        intro m hm hmk
        rcases eq_or_lt_of_le hm with rfl | hm2
        · simp
        · constructor
          · rintro (h | ⟨z, hzv, hz⟩)
            · omega
            · have h1 := (hinv (m - 1) (by omega) (by omega) z).mp hz
              have hsub : s.filter (· ≤ z) ⊆ s.filter (· < v) := fun x hx ↦
                Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
                  lt_of_le_of_lt (Finset.mem_filter.mp hx).2 hzv⟩
              have hle := Finset.card_le_card hsub
              omega
          · intro hle
            right
            have hne : (s.filter (· < v)).Nonempty :=
              Finset.card_pos.mp (by omega)
            let z := (s.filter (· < v)).max' hne
            have hz_mem := Finset.mem_filter.mp (Finset.max'_mem _ hne)
            refine ⟨z, hz_mem.2, (hinv (m - 1) (by omega) (by omega) z).mpr ?_⟩
            have hsub : s.filter (· < v) ⊆ s.filter (· ≤ z) := fun x hx ↦
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
                Finset.le_max' _ x hx⟩
            have hc := Finset.card_le_card hsub
            omega
      have hpat_iff : ∀ s' : Finset (Fin n),
          (∀ m : ℕ, 1 ≤ m → m ≤ k → ∀ y : Fin n,
            HasIncSubseq (τ ++ [v]) m y ↔ m ≤ (s'.filter (· ≤ y)).card) →
          (ContainsPattern (1 : Equiv.Perm (Fin k)) (τ ++ [v]) ↔ k ≤ s'.card) := by
        intro s' hinv'
        constructor
        · intro hpat
          rw [containsPattern_one_iff] at hpat
          rcases hpat with ⟨f, hf⟩
          obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
          have hhas : HasIncSubseq (τ ++ [v]) (k' + 1) ((τ ++ [v])[f (Fin.last k')]) :=
            ⟨f, hf, le_rfl⟩
          have hle := (hinv' (k' + 1) (by omega) le_rfl _).mp hhas
          exact hle.trans (Finset.card_le_card (Finset.filter_subset _ _))
        · intro hcard
          have hne : s'.Nonempty := Finset.card_pos.mp (by omega)
          let y := s'.max' hne
          have hsub : s' ⊆ s'.filter (· ≤ y) := fun x hx ↦
            Finset.mem_filter.mpr ⟨hx, Finset.le_max' _ x hx⟩
          have hhas : HasIncSubseq (τ ++ [v]) k y :=
            (hinv' k hk le_rfl y).mpr (hcard.trans (Finset.card_le_card hsub))
          obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
          rcases hhas with ⟨f, hf, -⟩
          exact (containsPattern_one_iff _).mpr ⟨f, hf⟩
      dsimp only [lisAlg]
      by_cases hne : (s.filter (fun x ↦ v ≤ x)).Nonempty
      · simp only [hne, ↓reduceDIte]
        set above := s.filter (fun x ↦ v ≤ x)
        set m₀ := above.min' hne
        have hm₀_mem : m₀ ∈ above := Finset.min'_mem above hne
        have hm₀_s : m₀ ∈ s := (Finset.mem_filter.mp hm₀_mem).1
        have hvm₀ : v ≤ m₀ := (Finset.mem_filter.mp hm₀_mem).2
        have hv_not : v ∉ s.erase m₀ := by
          intro hv
          have h1 := Finset.mem_erase.mp hv
          have h2 : v ∈ above := Finset.mem_filter.mpr ⟨h1.2, le_rfl⟩
          have h3 : m₀ ≤ v := Finset.min'_le above v h2
          exact h1.1 (le_antisymm h3 hvm₀).symm
        set s' := insert v (s.erase m₀)
        have hcard_s' : s'.card = s.card := by
          rw [Finset.card_insert_of_notMem hv_not, Finset.card_erase_add_one hm₀_s]
        have hinv' : ∀ m : ℕ, 1 ≤ m → m ≤ k → ∀ y : Fin n,
            HasIncSubseq (τ ++ [v]) m y ↔ m ≤ (s'.filter (· ≤ y)).card := by
          intro m hm hmk y
          rw [hasIncSubseq_snoc_iff hm, hinv m hm hmk y, hbelow m hm hmk]
          by_cases hyv : y < v
          · have hfilt : s'.filter (· ≤ y) = s.filter (· ≤ y) := by
              ext x
              simp only [s', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
              constructor
              · rintro ⟨rfl | ⟨-, hx⟩, hxy⟩
                · exact absurd (lt_of_le_of_lt hxy hyv) (lt_irrefl _)
                · exact ⟨hx, hxy⟩
              · rintro ⟨hx, hxy⟩
                refine ⟨Or.inr ⟨fun hxm ↦ ?_, hx⟩, hxy⟩
                subst hxm
                exact not_lt_of_ge (hvm₀.trans hxy) hyv
            rw [hfilt]
            simp [not_le_of_gt hyv]
          · push Not at hyv
            by_cases hym : y < m₀
            · have hsub_eq : s.filter (· ≤ y) = s.filter (· < v) := by
                ext x
                simp only [Finset.mem_filter]
                constructor
                · rintro ⟨hx, hxy⟩
                  refine ⟨hx, ?_⟩
                  by_contra hxv
                  push Not at hxv
                  have hle : m₀ ≤ x := Finset.min'_le above x (Finset.mem_filter.mpr ⟨hx, hxv⟩)
                  exact not_lt_of_ge (hle.trans hxy) hym
                · rintro ⟨hx, hxv⟩
                  exact ⟨hx, le_of_lt (lt_of_lt_of_le hxv hyv)⟩
              have hfilt : s'.filter (· ≤ y) = insert v (s.filter (· < v)) := by
                ext x
                simp only [s', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
                constructor
                · rintro ⟨rfl | ⟨-, hx⟩, hxy⟩
                  · exact Or.inl rfl
                  · right
                    have : x ∈ s.filter (· ≤ y) := Finset.mem_filter.mpr ⟨hx, hxy⟩
                    rw [hsub_eq] at this
                    exact Finset.mem_filter.mp this
                · rintro (rfl | ⟨hx, hxv⟩)
                  · exact ⟨Or.inl rfl, hyv⟩
                  · exact ⟨Or.inr ⟨fun hxm ↦ by subst hxm; exact not_lt_of_ge hvm₀ hxv, hx⟩,
                      le_of_lt (lt_of_lt_of_le hxv hyv)⟩
              have hv_not_below : v ∉ s.filter (· < v) := by simp
              rw [hfilt, Finset.card_insert_of_notMem hv_not_below, hsub_eq]
              simp only [hyv, true_and]
              omega
            · push Not at hym
              have hfilt_card : (s'.filter (· ≤ y)).card = (s.filter (· ≤ y)).card := by
                have h1 : s'.filter (· ≤ y) = insert v ((s.filter (· ≤ y)).erase m₀) := by
                  ext x
                  simp only [s', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
                  constructor
                  · rintro ⟨rfl | ⟨hxm, hx⟩, hxy⟩
                    · exact Or.inl rfl
                    · exact Or.inr ⟨hxm, hx, hxy⟩
                  · rintro (rfl | ⟨hxm, hx, hxy⟩)
                    · exact ⟨Or.inl rfl, hyv⟩
                    · exact ⟨Or.inr ⟨hxm, hx⟩, hxy⟩
                have hv_not' : v ∉ (s.filter (· ≤ y)).erase m₀ := fun h ↦
                  hv_not (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp h).1,
                    (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).1⟩)
                have hm₀_in : m₀ ∈ s.filter (· ≤ y) := Finset.mem_filter.mpr ⟨hm₀_s, hym⟩
                rw [h1, Finset.card_insert_of_notMem hv_not', Finset.card_erase_add_one hm₀_in]
              have hbelow_lt : (s.filter (· < v)).card < (s.filter (· ≤ y)).card := by
                refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
                · intro x hx
                  have := Finset.mem_filter.mp hx
                  exact Finset.mem_filter.mpr ⟨this.1, le_of_lt (lt_of_lt_of_le this.2 hyv)⟩
                · intro heq
                  have hm₀_in : m₀ ∈ s.filter (· ≤ y) := Finset.mem_filter.mpr ⟨hm₀_s, hym⟩
                  rw [← heq] at hm₀_in
                  exact not_lt_of_ge hvm₀ (Finset.mem_filter.mp hm₀_in).2
              rw [hfilt_card]
              simp only [hyv, true_and]
              omega
        refine ⟨?_, hinv'⟩
        rw [hpat_iff s' hinv', hcard_s']
        omega
      · simp only [hne, ↓reduceDIte]
        have hall_lt : ∀ x ∈ s, x < v := by
          intro x hx
          by_contra hge
          push Not at hge
          exact hne ⟨x, Finset.mem_filter.mpr ⟨hx, hge⟩⟩
        have hv_not : v ∉ s := fun hv ↦ lt_irrefl v (hall_lt v hv)
        set s' := insert v s
        have hcard_s' : s'.card = s.card + 1 := Finset.card_insert_of_notMem hv_not
        have hbelow_eq : s.filter (· < v) = s := by
          ext x
          simp only [Finset.mem_filter, and_iff_left_iff_imp]
          exact hall_lt x
        have hinv' : ∀ m : ℕ, 1 ≤ m → m ≤ k → ∀ y : Fin n,
            HasIncSubseq (τ ++ [v]) m y ↔ m ≤ (s'.filter (· ≤ y)).card := by
          intro m hm hmk y
          rw [hasIncSubseq_snoc_iff hm, hinv m hm hmk y, hbelow m hm hmk, hbelow_eq]
          by_cases hyv : y < v
          · have hfilt : s'.filter (· ≤ y) = s.filter (· ≤ y) := by
              ext x
              simp only [s', Finset.mem_filter, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hx, hxy⟩
                · exact absurd (lt_of_le_of_lt hxy hyv) (lt_irrefl _)
                · exact ⟨hx, hxy⟩
              · rintro ⟨hx, hxy⟩
                exact ⟨Or.inr hx, hxy⟩
            rw [hfilt]
            simp [not_le_of_gt hyv]
          · push Not at hyv
            have hfilt : s'.filter (· ≤ y) = s' := by
              ext x
              simp only [Finset.mem_filter, and_iff_left_iff_imp]
              intro hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact hyv
              · exact le_of_lt (lt_of_lt_of_le (hall_lt x hx') hyv)
            have hfilt_s : s.filter (· ≤ y) = s := by
              ext x
              simp only [Finset.mem_filter, and_iff_left_iff_imp]
              intro hx
              exact le_of_lt (lt_of_lt_of_le (hall_lt x hx) hyv)
            rw [hfilt, hfilt_s, hcard_s']
            simp only [hyv, true_and]
            omega
        by_cases hfull : s.card + 1 < k
        · simp only [hfull, ↓reduceDIte]
          refine ⟨?_, hinv'⟩
          rw [hpat_iff s' hinv', hcard_s']
          omega
        · simp only [hfull, ↓reduceDIte]
          rw [hpat_iff s' hinv', hcard_s']
          omega

private theorem sum_choose_add_one_le_pow {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    1 + ∑ r ∈ Finset.range k, n.choose r ≤ n ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
    · simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton,
        Nat.choose_zero_right, pow_one]
      omega
    · have ih' := ih hkpos
      rw [Finset.sum_range_succ]
      by_cases hn2 : n = 2
      · subst hn2
        have hsum : ∑ r ∈ Finset.range (k + 1), Nat.choose 2 r ≤ 4 := by
          have h3 : ∑ r ∈ Finset.range 3, Nat.choose 2 r = 4 := by decide
          by_cases hk2 : k + 1 ≤ 3
          · have := Finset.sum_le_sum_of_subset (f :=
            fun r ↦ Nat.choose 2 r) (Finset.range_mono hk2)
            omega
          · have hsplit : ∑ r ∈ Finset.range (k + 1), Nat.choose 2 r =
                ∑ r ∈ Finset.range 3, Nat.choose 2 r := by
              symm
              refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
              intro r _ hr
              have : 2 < r := by simp at hr; omega
              exact Nat.choose_eq_zero_of_lt this
            omega
        rw [← Finset.sum_range_succ]
        by_cases hk1 : k = 1
        · subst hk1
          decide
        · have : 2 ^ 3 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
      · have hn3 : 3 ≤ n := by omega
        have hch : n.choose k ≤ n ^ k := by
          have h1 : n.choose k * k.factorial ≤ n ^ k := by
            rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
            exact Nat.descFactorial_le_pow n k
          exact le_trans (Nat.le_mul_of_pos_right _ (Nat.factorial_pos k)) h1
        have hstep : n ^ k + n ^ k ≤ n ^ (k + 1) := by
          rw [pow_succ]
          nlinarith
        omega

/-- Lemma (`main.tex:341`) for `SequencePPM`: if $\pi$ is a monotone permutation of length $k$,
then $\pi\text{-}\mathrm{SequencePPM}_n$ can be solved with $k \cdot \lceil \log_2 n \rceil$ bits
of space for all $(k, n) \neq (1, 1)$. -/
theorem solvableInSpace_monotone_seqPpm {k n : ℕ} {π : Equiv.Perm (Fin k)}
    (hmon : IsMonotone π) (hne : k ≠ 1 ∨ n ≠ 1) :
    SolvableInSpace (seqPpmProblem π n) 1 (k * Nat.clog 2 n) := by
  have hinc : ∀ m : ℕ, (k ≠ 1 ∨ m ≠ 1) →
      SolvableInSpace (seqPpmProblem (1 : Equiv.Perm (Fin k)) m) 1 (k * Nat.clog 2 m) := by
    intro m hmne
    by_cases hk0 : k = 0
    · subst hk0
      refine solvableInSpace_of_fintype
        ({ init := (), update := fun _ _ ↦ (), output := fun _ ↦ true } :
          Algorithm Unit (Fin m) Bool) (by simp) (solvesInPasses_iff.mpr fun τ hτ ↦ ?_)
      have hτ' : IsSeqStream m τ := mem_seqPpmProblem_domain.mp hτ
      rw [mem_seqPpmProblem_yes]
      simp [hτ', Algorithm.run, containsPattern_of_length_zero]
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      by_cases hm2 : 2 ≤ m
      · refine solvableInSpace_of_fintype (lisAlg m k hk1) ?_ (solvesInPasses_iff.mpr ?_)
        · have hcard_eq : Fintype.card { s : Finset (Fin m) // s.card < k } =
              ∑ r ∈ Finset.range k, m.choose r := by
            rw [Fintype.card_subtype]
            have hbi : (Finset.univ.filter fun s : Finset (Fin m) ↦ s.card < k) =
                (Finset.range k).biUnion (fun r ↦ Finset.powersetCard r Finset.univ) := by
              ext s
              simp [Finset.mem_powersetCard]
            rw [hbi, Finset.card_biUnion]
            · refine Finset.sum_congr rfl fun r _ ↦ ?_
              simp [Finset.card_powersetCard]
            · intro r₁ _ r₂ _ hr
              change Disjoint _ _
              rw [Finset.disjoint_left]
              intro s hs1 hs2
              exact hr ((Finset.mem_powersetCard.mp hs1).2.symm.trans
                (Finset.mem_powersetCard.mp hs2).2)
          rw [Fintype.card_option, hcard_eq, add_comm]
          calc
            1 + ∑ r ∈ Finset.range k, m.choose r ≤ m ^ k := sum_choose_add_one_le_pow hm2 hk1
            _ ≤ (2 ^ Nat.clog 2 m) ^ k :=
              Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) m) k
            _ = 2 ^ (k * Nat.clog 2 m) := by rw [← pow_mul, mul_comm]
        · intro τ hτ
          have hτ' : IsSeqStream m τ := mem_seqPpmProblem_domain.mp hτ
          have hinv := lisAlg_invariant hk1 τ
          rw [repeatStream_one, Algorithm.run, mem_seqPpmProblem_yes]
          cases hst : (lisAlg m k hk1).state τ with
          | none =>
            rw [hst] at hinv
            simp [lisAlg, hτ', hinv]
          | some sSub =>
            rw [hst] at hinv
            simp [lisAlg, hinv.1]
      · have hmk : m < k := by omega
        refine solvableInSpace_of_fintype
          ({ init := (), update := fun _ _ ↦ (), output := fun _ ↦ false } :
            Algorithm Unit (Fin m) Bool)
          (by simpa using Nat.one_le_pow _ 2 (by decide))
          (solvesInPasses_iff.mpr fun τ hτ ↦ ?_)
        have hτ' : IsSeqStream m τ := mem_seqPpmProblem_domain.mp hτ
        have hno : ¬ ContainsPattern (1 : Equiv.Perm (Fin k)) τ := fun h ↦ by
          have := length_ge_of_containsPattern h
          have := hτ'.length_le
          omega
        rw [mem_seqPpmProblem_yes]
        simp [Algorithm.run, hno]
  rcases isMonotone_eq_iff π |>.mp hmon with rfl | rfl
  · exact hinc n hne
  · rw [show (Fin.revPerm : Equiv.Perm (Fin k)) = permComplement 1 by
      ext i; simp [permComplement_apply]]
    exact (solvableInSpace_complement_seqPpm_iff 1).mpr (hinc n hne)

/-- Lemma (`main.tex:341`) for `PPM`: if $\pi$ is a monotone permutation of length $k$, then
$\pi\text{-}\mathrm{PPM}_n$ can be solved with $k \cdot \lceil \log_2 n \rceil$ bits of space
for ALL $k, n \in \mathbb{N}$. -/
theorem solvableInSpace_monotone_ppm {k n : ℕ} {π : Equiv.Perm (Fin k)} (hmon : IsMonotone π) :
    SolvableInSpace (ppmProblem π n) 1 (k * Nat.clog 2 n) := by
  by_cases h : k = 1 ∧ n = 1
  · rcases h with ⟨rfl, rfl⟩
    refine solvableInSpace_of_fintype
      ({ init := (), update := fun _ _ ↦ (), output := fun _ ↦ true } :
        Algorithm Unit (Fin 1) Bool) (by simp) (solvesInPasses_iff.mpr fun τ hτ ↦ ?_)
    have hτ' : IsPermStream 1 τ := mem_ppmProblem_domain.mp hτ
    have hpat : ContainsPattern π τ := by
      have hlen : τ.length = 1 := hτ'.length_eq
      rw [containsPattern_iff]
      refine ⟨OrderEmbedding.ofStrictMono (fun _ ↦ ⟨0, by omega⟩) fun a b hab ↦ by
        fin_cases a; fin_cases b; exact absurd hab (lt_irrefl _), fun a b ↦ by
        fin_cases a; fin_cases b; simp⟩
    rw [mem_ppmProblem_yes]
    simp [hτ', hpat, Algorithm.run]
  · have hne : k ≠ 1 ∨ n ≠ 1 := not_and_or.mp h
    rcases solvableInSpace_iff.mp (solvableInSpace_monotone_seqPpm hmon hne) with ⟨m, A, hm, hsol⟩
    exact solvableInSpace_iff.mpr ⟨m, A, hm, hsol.of_ppm_of_seqPpm⟩

/-- Boundary counterexample for Lemma (`main.tex:341`) on `SequencePPM`: when $k = 1$ and $n = 1$,
$k \cdot \lceil \log_2 n \rceil = 0$ bits ($1$ state), whereas $1\text{-}\mathrm{SequencePPM}_1$
must distinguish the empty stream `[]` (avoiding `1`) from `[0]` (containing `1`). -/
theorem not_solvableInSpace_seqPpm_one_one :
    ¬ SolvableInSpace (seqPpmProblem (1 : Equiv.Perm (Fin 1)) 1) 1 (1 * Nat.clog 2 1) := by
  intro h
  rcases solvableInSpace_iff.mp h with ⟨m, A, hm, hsol⟩
  have hm1 : m ≤ 1 := by simpa using hm
  have hsub : Subsingleton (Fin m) := by
    rw [← Fintype.card_le_one_iff_subsingleton, Fintype.card_fin]
    exact hm1
  have hsol' := solvesInPasses_iff.mp hsol
  have h0 := hsol' [] (mem_seqPpmProblem_domain.mpr (isSeqStream_iff_nodup.mpr List.nodup_nil))
  have h1 := hsol' [0]
    (mem_seqPpmProblem_domain.mpr (isSeqStream_iff_nodup.mpr (List.nodup_singleton 0)))
  have heq : A.run (repeatStream 1 []) = A.run (repeatStream 1 [0]) := by
    change A.output _ = A.output _
    rw [Subsingleton.elim (A.state (repeatStream 1 [])) (A.state (repeatStream 1 [0]))]
  have hno : ¬ ContainsPattern (1 : Equiv.Perm (Fin 1)) ([] : List (Fin 1)) := fun hpat ↦ by
    have := length_ge_of_containsPattern hpat
    simp at this
  have hyes : ContainsPattern (1 : Equiv.Perm (Fin 1)) ([0] : List (Fin 1)) := by
    rw [containsPattern_iff]
    exact ⟨OrderEmbedding.ofStrictMono (fun _ ↦ ⟨0, by decide⟩) fun a b hab ↦ by
      fin_cases a; fin_cases b; exact absurd hab (lt_irrefl _),
      fun a b ↦ by fin_cases a; fin_cases b; simp⟩
  rw [mem_seqPpmProblem_yes] at h0 h1
  have hfalse : A.run (repeatStream 1 []) ≠ true := fun ht ↦ hno (h0.mp ht).2
  have htrue : A.run (repeatStream 1 [0]) = true :=
    h1.mpr ⟨isSeqStream_iff_nodup.mpr (List.nodup_singleton 0), hyes⟩
  exact hfalse (heq.trans htrue)

/-! ### Davenport–Schinzel order-2 bound and Lemma `p:lb-mon2` (`main.tex:436`) -/

/-- A list avoids alternating `a ... b ... a ... b` subsequences (`a ≠ b`). -/
def AvoidsABAB {α : Type*} (w : List α) : Prop :=
  ∀ i j k l : Fin w.length, i < j → j < k → k < l → w[i] = w[k] → w[j] = w[l] → w[i] = w[j]

/-- No two adjacent entries of `w` are equal. -/
def NoAdjEq {α : Type*} (w : List α) : Prop :=
  ∀ i : ℕ, (hi : i + 1 < w.length) → w[i]'(by omega) ≠ w[i + 1]'hi

private theorem avoidsABAB_sublist {α : Type*} {u w : List α} (hsub : List.Sublist u w)
    (h : AvoidsABAB w) : AvoidsABAB u := by
  have hemb : ∃ e : Fin u.length ↪o Fin w.length, ∀ i : Fin u.length, w[e i] = u[i] := by
    clear h
    induction hsub with
    | slnil => exact ⟨OrderEmbedding.ofStrictMono Fin.elim0 fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    | cons a _ ih =>
      rcases ih with ⟨e, he⟩
      let g : Fin _ ↪o Fin (_ + 1) :=
        OrderEmbedding.ofStrictMono (fun i ↦ (e i).succ) fun x y hxy ↦
          Fin.succ_lt_succ_iff.mpr (e.strictMono hxy)
      have hg : ∀ i, g i = (e i).succ := fun _ ↦ rfl
      refine ⟨g, fun i ↦ ?_⟩
      simp only [Fin.getElem_fin, hg, Fin.val_succ, List.getElem_cons_succ]
      exact he i
    | cons_cons a _ ih =>
      rcases ih with ⟨e, he⟩
      let gFun : Fin (_ + 1) → Fin (_ + 1) := Fin.cases 0 (fun i ↦ (e i).succ)
      have hg : StrictMono gFun := by
        intro x y
        refine Fin.cases ?_ (fun x' ↦ ?_) x
        · refine Fin.cases (fun h ↦ absurd h (lt_irrefl _)) (fun y' _ ↦ Fin.succ_pos _) y
        · refine Fin.cases (fun h ↦ absurd h (Fin.not_lt_zero _))
            (fun y' h ↦ Fin.succ_lt_succ_iff.mpr (e.strictMono (Fin.succ_lt_succ_iff.mp h))) y
      let g : Fin (_ + 1) ↪o Fin (_ + 1) := OrderEmbedding.ofStrictMono gFun hg
      have hgeq : ∀ i, g i = gFun i := fun _ ↦ rfl
      refine ⟨g, fun i ↦ ?_⟩
      refine Fin.cases ?_ (fun i' ↦ ?_) i
      · rfl
      · simp only [Fin.getElem_fin, hgeq, gFun, Fin.cases_succ, Fin.val_succ,
          List.getElem_cons_succ]
        exact he i'
  rcases hemb with ⟨e, he⟩
  intro i j k l hij hjk hkl hik hjl
  rw [← he i, ← he j]
  exact h (e i) (e j) (e k) (e l) (e.strictMono hij) (e.strictMono hjk) (e.strictMono hkl)
    (by rw [he i, he k, hik]) (by rw [he j, he l, hjl])

/-- **Davenport–Schinzel order-2 bound**: any nonempty sequence over `m` distinct symbols with no
adjacent equal elements and no alternating `a ... b ... a ... b` subsequence has length at most
`2 * m - 1`. -/
theorem davenport_schinzel_order_two_bound {α : Type*} [DecidableEq α] :
    ∀ n : ℕ, ∀ w : List α,
      w.length = n → 0 < w.length → AvoidsABAB w → NoAdjEq w →
      w.length + 1 ≤ 2 * w.toFinset.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hlen hpos habab hnoadj
    by_cases hnd : w.Nodup
    · have hcard : w.length = w.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      omega
    · have hex : ∃ (i j : ℕ) (hi : i < w.length) (hj : j < w.length),
          i < j ∧ w[i]'hi = w[j]'hj := by
        rw [List.nodup_iff_injective_getElem] at hnd
        unfold Function.Injective at hnd
        push Not at hnd
        rcases hnd with ⟨i, j, heq, hne⟩
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact ⟨i.val, j.val, i.isLt, j.isLt, hlt, heq⟩
        · exact ⟨j.val, i.val, j.isLt, i.isLt, hgt, heq.symm⟩
      have hex_d : ∃ d : ℕ, ∃ (i : ℕ) (hid : i + d < w.length), 0 < d ∧
          w[i]'(by omega) = w[i + d]'hid := by
        rcases hex with ⟨i, j, hi, hj, hij, heq⟩
        exact ⟨j - i, i, by omega, by omega, by simpa [Nat.add_sub_of_le hij.le] using heq⟩
      classical
      let d := Nat.find hex_d
      obtain ⟨i, hid, hdpos, hwi⟩ := Nat.find_spec hex_d
      set a := w[i]'(by omega)
      let u := w.take i
      let v := (w.drop (i + 1)).take (d - 1)
      let z := w.drop (i + d + 1)
      have hu_len : u.length = i := List.length_take_of_le (by omega)
      have hv_len : v.length = d - 1 := by
        simp only [v, List.length_take, List.length_drop]
        omega
      have hw_eq : w = u ++ [a] ++ v ++ [a] ++ z := by
        have h1 : w = u ++ a :: w.drop (i + 1) := by
          have := (List.take_append_drop i w).symm
          rw [List.drop_eq_getElem_cons (by omega : i < w.length)] at this
          exact this
        have h2 : w.drop (i + 1) = v ++ w[i + d]'(by omega) :: z := by
          have hget : (w.drop (i + 1))[d - 1]'(by simp; omega) = w[i + d]'(by omega) := by
            simp only [List.getElem_drop]
            congr 1; omega
          have hdrop : (w.drop (i + 1)).drop (d - 1 + 1) = z := by
            simp only [z, List.drop_drop]
            congr 1; omega
          have h3 := (List.take_append_drop (d - 1) (w.drop (i + 1))).symm
          rw [List.drop_eq_getElem_cons (by simp; omega : d - 1 < (w.drop (i + 1)).length),
            hget, hdrop] at h3
          exact h3
        rw [h1, h2, ← hwi]
        simp [List.append_assoc]
      have hd2 : 2 ≤ d := by
        by_contra hlt
        have hd_eq : i + d = i + 1 := by omega
        have hwi' : w[i]'(by omega) = w[i + 1]'(by omega) := by
          convert hwi using 2
          exact hd_eq.symm
        exact hnoadj i (by omega) hwi'
      have ha_not_v : a ∉ v := by
        intro ha
        obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem ha
        have hlt_d : k + 1 < d := by omega
        have hmin := Nat.find_min hex_d hlt_d
        push Not at hmin
        have hget : w[i + (k + 1)]'(by omega) = a := by
          simp only [v, List.getElem_take, List.getElem_drop] at hkeq
          have hk_eq : i + 1 + k = i + (k + 1) := by omega
          simpa [hk_eq] using hkeq
        exact hmin i (by omega) (by omega) hget.symm
      let w₂ := u ++ [a] ++ z
      have hdisj : Disjoint v.toFinset w₂.toFinset := by
        rw [Finset.disjoint_left]
        intro b hbv hbw2
        have hbv' := List.mem_toFinset.mp hbv
        have hne_ab : b ≠ a := fun h ↦ ha_not_v (h ▸ hbv')
        obtain ⟨kv, hkv, hkv_eq⟩ := List.getElem_of_mem hbv'
        have hkv_w : w[i + 1 + kv]'(by omega) = b := by
          simp only [v, List.getElem_take, List.getElem_drop] at hkv_eq
          exact hkv_eq
        have hbw2' := List.mem_toFinset.mp hbw2
        simp only [w₂, List.mem_append, List.mem_singleton] at hbw2'
        rcases hbw2' with (hbu | rfl) | hbz
        · obtain ⟨ku, hku, hku_eq⟩ := List.getElem_of_mem hbu
          have hku_w : w[ku]'(by omega) = b := by
            simpa [u, List.getElem_take] using hku_eq
          have heq := habab ⟨ku, by omega⟩ ⟨i, by omega⟩ ⟨i + 1 + kv, by omega⟩
            ⟨i + d, hid⟩ (by change ku < i; omega) (by change i < i + 1 + kv; omega)
            (by change i + 1 + kv < i + d; omega)
            (by simp [Fin.getElem_fin, hku_w, hkv_w])
            (by simpa [Fin.getElem_fin, hwi])
          simp only [Fin.getElem_fin, hku_w] at heq
          exact hne_ab heq
        · exact hne_ab rfl
        · obtain ⟨kz, hkz, hkz_eq⟩ := List.getElem_of_mem hbz
          have hkz_w : w[i + d + 1 + kz]'(by simp [z] at hkz; omega) = b := by
            simpa [z, List.getElem_drop] using hkz_eq
          have heq := habab ⟨i, by omega⟩ ⟨i + 1 + kv, by omega⟩ ⟨i + d, hid⟩
            ⟨i + d + 1 + kz, by simp [z] at hkz; omega⟩
            (by change i < i + 1 + kv; omega) (by change i + 1 + kv < i + d; omega)
            (by change i + d < i + d + 1 + kz; omega)
            (by simpa [Fin.getElem_fin, hwi])
            (by simp [Fin.getElem_fin, hkv_w, hkz_w])
          simp only [Fin.getElem_fin, hkv_w] at heq
          exact hne_ab heq.symm
      have hunion : w.toFinset = v.toFinset ∪ w₂.toFinset := by
        ext x
        rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset, List.mem_toFinset, hw_eq]
        simp only [w₂, List.mem_append, List.mem_singleton]
        tauto
      have hcard_split : w.toFinset.card = v.toFinset.card + w₂.toFinset.card := by
        rw [hunion, Finset.card_union_of_disjoint hdisj]
      have hv_sub : List.Sublist v w := by
        rw [hw_eq]
        have h1 : List.Sublist v (v ++ ([a] ++ z)) := List.sublist_append_left v ([a] ++ z)
        have h2 : List.Sublist (v ++ ([a] ++ z)) ((u ++ [a]) ++ (v ++ ([a] ++ z))) :=
          List.sublist_append_right (u ++ [a]) (v ++ ([a] ++ z))
        simpa [List.append_assoc] using h1.trans h2
      have hw2_sub : List.Sublist w₂ w := by
        rw [hw_eq]
        have h1 : List.Sublist ((u ++ [a]) ++ z) ((u ++ [a]) ++ ((v ++ [a]) ++ z)) :=
          List.Sublist.append_left (List.sublist_append_right (v ++ [a]) z) (u ++ [a])
        change List.Sublist ((u ++ [a]) ++ z) _
        simp only [List.append_assoc] at h1 ⊢
        exact h1
      have hv_noadj : NoAdjEq v := by
        intro k hk
        have h1 : v[k]'(by omega) = w[i + 1 + k]'(by omega) := by
          simp [v, List.getElem_take, List.getElem_drop]
        have h2 : v[k + 1]'hk = w[i + 1 + k + 1]'(by omega) := by
          simp only [v, List.getElem_take, List.getElem_drop]
          congr 1
        rw [h1, h2]
        exact hnoadj (i + 1 + k) (by omega)
      have hw2_noadj : NoAdjEq w₂ := by
        intro k hk
        have hlen2 : w₂.length = i + 1 + z.length := by simp [w₂, hu_len]; omega
        have hua_len : (u ++ [a]).length = i + 1 := by simp [hu_len]
        by_cases hk1 : k + 1 < i
        · have h1 : w₂[k]'(by omega) = w[k]'(by omega) := by
            simp only [w₂]
            rw [List.getElem_append_left (by omega : k < (u ++ [a]).length),
              List.getElem_append_left (by omega : k < u.length)]
            simp [u, List.getElem_take]
          have h2 : w₂[k + 1]'hk = w[k + 1]'(by omega) := by
            simp only [w₂]
            rw [List.getElem_append_left (by omega : k + 1 < (u ++ [a]).length),
              List.getElem_append_left (by omega : k + 1 < u.length)]
            simp [u, List.getElem_take]
          rw [h1, h2]
          exact hnoadj k (by omega)
        · by_cases hk2 : k + 1 = i
          · have h1 : w₂[k]'(by omega) = w[k]'(by omega) := by
              simp only [w₂]
              rw [List.getElem_append_left (by omega : k < (u ++ [a]).length),
                List.getElem_append_left (by omega : k < u.length)]
              simp [u, List.getElem_take]
            have h2 : w₂[k + 1]'hk = w[k + 1]'(by omega) := by
              simp only [w₂]
              rw [List.getElem_append_left (by omega : k + 1 < (u ++ [a]).length),
                List.getElem_append_right (by omega : u.length ≤ k + 1)]
              simp [hk2, hu_len, a]
            rw [h1, h2]
            exact hnoadj k (by omega)
          · by_cases hk3 : k = i
            · have h1 : w₂[k]'(by omega) = w[i + d]'(by omega) := by
                rw [← hwi]
                simp only [w₂]
                rw [List.getElem_append_left (by omega : k < (u ++ [a]).length),
                  List.getElem_append_right (by omega : u.length ≤ k)]
                simp [hk3, hu_len]
              have h2 : w₂[k + 1]'hk = w[i + d + 1]'(by simp [z] at hlen2; omega) := by
                have hgt : (u ++ [a]).length ≤ k + 1 := by omega
                simp only [w₂]
                rw [List.getElem_append_right hgt]
                simp [hua_len, hk3, z]
              rw [h1, h2]
              exact hnoadj (i + d) (by simp [z] at hlen2; omega)
            · have hgt1 : (u ++ [a]).length ≤ k := by omega
              have hgt2 : (u ++ [a]).length ≤ k + 1 := by omega
              have h1 : w₂[k]'(by omega) =
                  w[i + d + 1 + (k - (i + 1))]'(by simp [z] at hlen2; omega) := by
                simp only [w₂]
                rw [List.getElem_append_right hgt1]
                simp [hua_len, z]
              have h2 : w₂[k + 1]'hk =
                  w[i + d + 1 + (k - (i + 1)) + 1]'(by simp [z] at hlen2; omega) := by
                simp only [w₂]
                rw [List.getElem_append_right hgt2]
                simp only [hua_len, z, List.getElem_drop]
                congr 1; omega
              rw [h1, h2]
              exact hnoadj (i + d + 1 + (k - (i + 1))) (by simp [z] at hlen2; omega)
      have hw_len_split : w.length = v.length + w₂.length + 1 := by
        rw [hw_eq]
        simp only [w₂, List.length_append, List.length_singleton]
        omega
      have hv_pos : 0 < v.length := by omega
      have hw2_pos : 0 < w₂.length := by simp [w₂]
      have h1 := ih v.length (by omega) v rfl hv_pos (avoidsABAB_sublist hv_sub habab) hv_noadj
      have h2 := ih w₂.length (by omega) w₂ rfl hw2_pos (avoidsABAB_sublist hw2_sub habab) hw2_noadj
      omega

/-- Collapse consecutive equal elements of a list. -/
private def collapseAdj {α : Type*} [DecidableEq α] : List α → List α
  | [] => []
  | [a] => [a]
  | a :: b :: xs => if a = b then collapseAdj (b :: xs) else a :: collapseAdj (b :: xs)

private theorem collapseAdj_sublist {α : Type*} [DecidableEq α] (w : List α) :
    List.Sublist (collapseAdj w) w := by
  match w with
  | [] => exact List.Sublist.slnil
  | [_] => exact List.Sublist.refl _
  | a :: b :: xs =>
    dsimp only [collapseAdj]
    split_ifs
    · exact List.Sublist.cons a (collapseAdj_sublist (b :: xs))
    · exact List.Sublist.cons_cons a (collapseAdj_sublist (b :: xs))

private theorem collapseAdj_toFinset {α : Type*} [DecidableEq α] (w : List α) :
    (collapseAdj w).toFinset = w.toFinset := by
  match w with
  | [] => rfl
  | [_] => rfl
  | a :: b :: xs =>
    dsimp only [collapseAdj]
    split_ifs with h
    · subst h
      rw [collapseAdj_toFinset (a :: xs)]
      simp [List.toFinset_cons]
    · simp only [List.toFinset_cons]
      rw [collapseAdj_toFinset (b :: xs), List.toFinset_cons]

private theorem collapseAdj_head_eq {α : Type*} [DecidableEq α] (a : α) (xs : List α) :
    ∃ ys, collapseAdj (a :: xs) = a :: ys := by
  match xs with
  | [] => exact ⟨[], rfl⟩
  | b :: rest =>
    dsimp only [collapseAdj]
    split_ifs with h
    · subst h; exact collapseAdj_head_eq a rest
    · exact ⟨collapseAdj (b :: rest), rfl⟩

private theorem collapseAdj_noAdjEq {α : Type*} [DecidableEq α] (w : List α) :
    NoAdjEq (collapseAdj w) := by
  match w with
  | [] => intro i hi; simp [collapseAdj] at hi
  | [_] => intro i hi; simp [collapseAdj] at hi
  | a :: b :: xs =>
    dsimp only [collapseAdj]
    split_ifs with h
    · exact collapseAdj_noAdjEq (b :: xs)
    · have ih := collapseAdj_noAdjEq (b :: xs)
      obtain ⟨ys, hys⟩ := collapseAdj_head_eq b xs
      intro i hi
      cases i with
      | zero =>
        simp only [hys, List.getElem_cons_zero, List.getElem_cons_succ]
        exact h
      | succ i' =>
        simp only [List.getElem_cons_succ]
        exact ih i' (by simp at hi; omega)

private theorem collapseAdj_length_add_adjCount {α : Type*} [DecidableEq α] (w : List α) :
    (collapseAdj w).length +
      ((Finset.range (w.length - 1)).filter fun i ↦
        if hi : i + 1 < w.length then w[i]'(by omega) = w[i + 1]'hi else False).card =
      w.length := by
  match w with
  | [] => simp [collapseAdj]
  | [_] => simp [collapseAdj]
  | a :: b :: xs =>
    have ih := collapseAdj_length_add_adjCount (b :: xs)
    -- Split the filter on `range (xs.length + 1)` into `0` and `{i + 1 | i ∈ range xs.length}`.
    have hsplit : ((Finset.range ((a :: b :: xs).length - 1)).filter fun i ↦
        if hi : i + 1 < (a :: b :: xs).length then
          (a :: b :: xs)[i]'(by omega) = (a :: b :: xs)[i + 1]'hi
        else False).card =
        (if a = b then 1 else 0) +
        ((Finset.range ((b :: xs).length - 1)).filter fun i ↦
          if hi : i + 1 < (b :: xs).length then
            (b :: xs)[i]'(by omega) = (b :: xs)[i + 1]'hi
          else False).card := by
      have hr : Finset.range ((a :: b :: xs).length - 1) =
          insert 0 ((Finset.range ((b :: xs).length - 1)).image Nat.succ) := by
        ext k
        simp only [List.length_cons, Nat.add_sub_cancel, Finset.mem_range, Finset.mem_insert,
          Finset.mem_image]
        cases k with
        | zero => simp
        | succ k' => simp
      rw [hr, Finset.filter_insert]
      have hfilt_img : ((Finset.range ((b :: xs).length - 1)).image Nat.succ).filter (fun i ↦
          if hi : i + 1 < (a :: b :: xs).length then
            (a :: b :: xs)[i]'(by omega) = (a :: b :: xs)[i + 1]'hi
          else False) =
          ((Finset.range ((b :: xs).length - 1)).filter fun i ↦
            if hi : i + 1 < (b :: xs).length then
              (b :: xs)[i]'(by omega) = (b :: xs)[i + 1]'hi
            else False).image Nat.succ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_image, List.length_cons]
        constructor
        · rintro ⟨⟨j, hj, rfl⟩, hk⟩
          refine ⟨j, ⟨hj, ?_⟩, rfl⟩
          simp only [Finset.mem_range, Nat.add_sub_cancel] at hj
          have h1 : j + 1 < xs.length + 1 := by omega
          have h2 : j + 1 + 1 < xs.length + 1 + 1 := by omega
          simpa [h1, h2] using hk
        · rintro ⟨j, ⟨hj, hk⟩, rfl⟩
          refine ⟨⟨j, hj, rfl⟩, ?_⟩
          simp only [Finset.mem_range, Nat.add_sub_cancel] at hj
          have h1 : j + 1 < xs.length + 1 := by omega
          have h2 : j + 1 + 1 < xs.length + 1 + 1 := by omega
          simpa [h1, h2] using hk
      rw [hfilt_img]
      set S_rest := (Finset.range ((b :: xs).length - 1)).filter fun i ↦
        if hi : i + 1 < (b :: xs).length then
          (b :: xs)[i]'(by omega) = (b :: xs)[i + 1]'hi
        else False
      have h0not' : 0 ∉ S_rest.image Nat.succ := by simp
      have hcond : (if hi : 0 + 1 < (a :: b :: xs).length then
          (a :: b :: xs)[0]'(by omega) = (a :: b :: xs)[0 + 1]'hi else False) ↔ a = b := by
        simp
      have hite : (if (if hi : 0 + 1 < (a :: b :: xs).length then
            (a :: b :: xs)[0]'(by omega) = (a :: b :: xs)[0 + 1]'hi else False) then
            insert 0 (S_rest.image Nat.succ) else S_rest.image Nat.succ) =
          if a = b then insert 0 (S_rest.image Nat.succ) else S_rest.image Nat.succ := by
        simp only [propext hcond]
      rw [hite]
      by_cases hab : a = b
      · simp only [hab, ↓reduceIte, Finset.card_insert_of_notMem h0not',
          Finset.card_image_of_injective _ Nat.succ_injective]
        omega
      · simp only [hab, ↓reduceIte, Finset.card_image_of_injective _ Nat.succ_injective]
        omega
    rw [hsplit]
    dsimp only [collapseAdj]
    split_ifs with h <;> simp only [List.length_cons] at ih ⊢ <;> omega

/-- State-trace length bound for `21`-$\mathrm{PPM}_n$: any deterministic 1-pass streaming
algorithm solving `21`-$\mathrm{PPM}_n$ with `m` states satisfies `n + 2 ≤ 3 * m`. -/
private theorem rev2_ppm_state_lb {n m : ℕ} (A : Algorithm (Fin m) (Fin n) Bool)
    (hsol : SolvesInPasses A 1 (ppmProblem (Fin.revPerm : Equiv.Perm (Fin 2)) n)) :
    n + 2 ≤ 3 * m := by
  have hsol' := solvesInPasses_iff.mp hsol
  let idStream : List (Fin n) := List.finRange n
  have hid_perm : IsPermStream n idStream := isPermStream_iff_perm.mpr List.Perm.rfl
  have hid_no21 : ¬ ContainsPattern (Fin.revPerm : Equiv.Perm (Fin 2)) idStream := by
    rw [containsPattern_revPerm_iff]
    rintro ⟨f, hanti⟩
    have hlt := hanti (show (0 : Fin 2) < 1 by decide)
    have hidx : (f 0).val < (f 1).val := f.strictMono (by decide)
    simp only [Fin.getElem_fin, idStream, List.getElem_finRange] at hlt
    exact lt_asymm hlt hidx
  have hrej : A.run idStream ≠ true := by
    intro ht
    have h1 := hsol' idStream (mem_ppmProblem_domain.mpr hid_perm)
    rw [repeatStream_one, mem_ppmProblem_yes] at h1
    exact hid_no21 (h1.mp ht).2
  have hdiff_state : ∀ τ : List (Fin n), IsPermStream n τ →
      ContainsPattern (Fin.revPerm : Equiv.Perm (Fin 2)) τ → A.state τ ≠ A.state idStream := by
    intro τ hτ h21 heq
    have h1 := hsol' τ (mem_ppmProblem_domain.mpr hτ)
    rw [repeatStream_one, mem_ppmProblem_yes] at h1
    have ht : A.run τ = true := h1.mpr ⟨hτ, h21⟩
    have hrun_eq : A.run τ = A.run idStream := congrArg A.output heq
    exact hrej (hrun_eq ▸ ht)
  let w : List (Fin m) := (List.finRange (n + 1)).map fun i ↦ A.state (idStream.take i.val)
  have hw_len : w.length = n + 1 := by simp [w]
  have hw_get : ∀ i : ℕ, (hi : i ≤ n) → w[i]'(by omega) = A.state (idStream.take i) := fun i hi ↦ by
    simp [w]
  let seg (a b : ℕ) : List (Fin n) := (idStream.drop a).take (b - a)
  have hseg_len : ∀ a b : ℕ, a ≤ b → b ≤ n → (seg a b).length = b - a := by
    intro a b hab hbn
    simp only [seg, idStream, List.length_take, List.length_drop, List.length_finRange]
    omega
  have hseg_get0 : ∀ (a b : ℕ) (hab : a < b) (hbn : b ≤ n),
      (seg a b)[0]'(by rw [hseg_len a b (le_of_lt hab) hbn]; omega) = ⟨a, by omega⟩ := by
    intro a b hab hbn
    simp [seg, idStream]
  have hseg_concat : ∀ a b : ℕ, a ≤ b → b ≤ n → idStream.take a ++ seg a b = idStream.take b := by
    intro a b hab hbn
    have h1 : idStream.take b = idStream.take a ++ (idStream.drop a).take (b - a) := by
      have := (List.take_append_drop a (idStream.take b)).symm
      rw [List.take_take, Nat.min_eq_left hab, List.drop_take] at this
      exact this
    exact h1.symm
  have hseg_state : ∀ a b : ℕ, a ≤ b → b ≤ n →
      A.stateFrom (A.state (idStream.take a)) (seg a b) = A.state (idStream.take b) := by
    intro a b hab hbn
    rw [← Algorithm.state_append, hseg_concat a b hab hbn]
  -- Core contradiction for any `i < j < k < l ≤ n` with `w[i] = w[k]` and `w[j] = w[l]`.
  have hno_cross : ∀ i j k l : ℕ, i < j → j < k → k < l → l ≤ n →
      A.state (idStream.take i) = A.state (idStream.take k) →
      A.state (idStream.take j) = A.state (idStream.take l) → False := by
    intro i j k l hij hjk hkl hln hqi hqj
    let p := idStream.take i
    let b₁ := seg i j
    let b₂ := seg j k
    let b₃ := seg k l
    let s := idStream.drop l
    let τ := p ++ (b₃ ++ b₂ ++ b₁) ++ s
    have horig : idStream = p ++ (b₁ ++ b₂ ++ b₃) ++ s := by
      simp only [p, b₁, b₂, b₃, s, ← List.append_assoc]
      rw [hseg_concat i j (le_of_lt hij) (by omega),
        hseg_concat j k (le_of_lt hjk) (by omega),
        hseg_concat k l (le_of_lt hkl) (by omega), List.take_append_drop]
    have hperm_mid : (b₃ ++ b₂ ++ b₁).Perm (b₁ ++ b₂ ++ b₃) := by
      refine List.Perm.trans List.perm_append_comm ?_
      refine List.Perm.trans (List.Perm.append_left b₁ List.perm_append_comm) ?_
      simp [List.append_assoc]
    have hperm_τ : IsPermStream n τ := by
      rw [isPermStream_iff_perm]
      refine List.Perm.trans ?_ (isPermStream_iff_perm.mp hid_perm)
      rw [horig]
      exact List.Perm.append_right s (List.Perm.append_left p hperm_mid)
    have hst_τ : A.state τ = A.state idStream := by
      have h1 : A.state (p ++ b₃) = A.state (idStream.take j) := by
        rw [Algorithm.state_append, show A.state p = A.state (idStream.take k) from hqi,
          hseg_state k l (le_of_lt hkl) hln, hqj]
      have h2 : A.state (p ++ b₃ ++ b₂) = A.state (idStream.take i) := by
        rw [Algorithm.state_append, h1, hseg_state j k (le_of_lt hjk) (by omega), hqi]
      have h3 : A.state (p ++ b₃ ++ b₂ ++ b₁) = A.state (idStream.take l) := by
        rw [Algorithm.state_append, h2, hseg_state i j (le_of_lt hij) (by omega), hqj]
      have hτ_eq : τ = p ++ b₃ ++ b₂ ++ b₁ ++ s := by simp [τ, List.append_assoc]
      rw [hτ_eq, Algorithm.state_append, h3, ← Algorithm.state_append, List.take_append_drop]
    have hlen_p : p.length = i := List.length_take_of_le (by simp [idStream]; omega)
    have hlen_b3 : b₃.length = l - k := hseg_len k l (le_of_lt hkl) hln
    have hlen_b2 : b₂.length = k - j := hseg_len j k (le_of_lt hjk) (by omega)
    have hlen_b1 : b₁.length = j - i := hseg_len i j (le_of_lt hij) (by omega)
    have hlen_τ : τ.length = n := hperm_τ.length_eq
    have h21 : ContainsPattern (Fin.revPerm : Equiv.Perm (Fin 2)) τ := by
      rw [containsPattern_revPerm_iff]
      let idx1 : Fin τ.length := ⟨i, by omega⟩
      let idx2 : Fin τ.length := ⟨i + (l - k) + (k - j), by omega⟩
      have hlt_idx : idx1 < idx2 := by change i < i + (l - k) + (k - j); omega
      let gFun : Fin 2 → Fin τ.length := fun t ↦ if t = 0 then idx1 else idx2
      have hg_strict : StrictMono gFun := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> (try exact absurd hab (by decide))
        exact hlt_idx
      let g : Fin 2 ↪o Fin τ.length := OrderEmbedding.ofStrictMono gFun hg_strict
      have hval1 : τ[idx1.val] = ⟨k, by omega⟩ := by
        have hτ_eq : τ = p ++ (b₃ ++ (b₂ ++ b₁ ++ s)) := by simp [τ, List.append_assoc]
        have : τ[i]'(by omega) = b₃[0]'(by omega) := by
          simp only [hτ_eq, List.getElem_append_right (by omega : p.length ≤ i), hlen_p,
            Nat.sub_self, List.getElem_append_left (by omega : 0 < b₃.length)]
        rw [this, hseg_get0 k l hkl hln]
      have hval2 : τ[idx2.val] = ⟨i, by omega⟩ := by
        have hτ_eq : τ = (p ++ b₃ ++ b₂) ++ (b₁ ++ s) := by simp [τ, List.append_assoc]
        have hpre_len : (p ++ b₃ ++ b₂).length = i + (l - k) + (k - j) := by
          simp [hlen_p, hlen_b3, hlen_b2]; omega
        have hge : (p ++ b₃ ++ b₂).length ≤ i + (l - k) + (k - j) := by omega
        have : τ[i + (l - k) + (k - j)]'(by omega) = b₁[0]'(by omega) := by
          simp only [hτ_eq]
          rw [List.getElem_append_right hge]
          simp only [hpre_len, Nat.sub_self, List.getElem_append_left (by omega : 0 < b₁.length)]
        rw [this, hseg_get0 i j hij (by omega)]
      refine ⟨g, fun a b hab ↦ ?_⟩
      fin_cases a <;> fin_cases b <;> (try exact absurd hab (by decide))
      change τ[idx2.val] < τ[idx1.val]
      rw [hval1, hval2]
      change i < k
      omega
    exact hdiff_state τ hperm_τ h21 hst_τ
  -- 1. `w` avoids `abab`.
  have hw_abab : AvoidsABAB w := by
    intro i j k l hij hjk hkl hik hjl
    exfalso
    have hqi : A.state (idStream.take i.val) = A.state (idStream.take k.val) := by
      simpa [Fin.getElem_fin, hw_get i.val (by omega), hw_get k.val (by omega)] using hik
    have hqj : A.state (idStream.take j.val) = A.state (idStream.take l.val) := by
      simpa [Fin.getElem_fin, hw_get j.val (by omega), hw_get l.val (by omega)] using hjl
    exact hno_cross i.val j.val k.val l.val hij hjk hkl (by omega) hqi hqj
  -- 2. No three consecutive states in `w` are equal (swapping `i` and `i + 1`).
  have hno_triple : ∀ i : ℕ, i + 2 ≤ n →
      A.state (idStream.take i) = A.state (idStream.take (i + 1)) →
      A.state (idStream.take (i + 1)) = A.state (idStream.take (i + 2)) → False := by
    intro i hi2 h01 h12
    let x₀ : Fin n := ⟨i, by omega⟩
    let x₁ : Fin n := ⟨i + 1, by omega⟩
    have hstep0 : idStream.take (i + 1) = idStream.take i ++ [x₀] := by
      rw [← hseg_concat i (i + 1) (by omega) (by omega)]
      congr 1
      have hlen1 : (seg i (i + 1)).length = 1 := by
        rw [hseg_len i (i + 1) (by omega) (by omega)]; omega
      have h0 : (seg i (i + 1))[0]'(by omega) = x₀ := hseg_get0 i (i + 1) (by omega) (by omega)
      rcases hseg : seg i (i + 1) with _ | ⟨a, _ | ⟨b, t⟩⟩
      · simp [hseg] at hlen1
      · simp only [hseg, List.getElem_cons_zero] at h0
        rw [h0]
      · simp [hseg] at hlen1
    have hstep1 : idStream.take (i + 2) = idStream.take (i + 1) ++ [x₁] := by
      rw [← hseg_concat (i + 1) (i + 2) (by omega) (by omega)]
      congr 1
      have hlen1 : (seg (i + 1) (i + 2)).length = 1 := by
        rw [hseg_len (i + 1) (i + 2) (by omega) (by omega)]; omega
      have h0 : (seg (i + 1) (i + 2))[0]'(by omega) = x₁ :=
        hseg_get0 (i + 1) (i + 2) (by omega) (by omega)
      rcases hseg : seg (i + 1) (i + 2) with _ | ⟨a, _ | ⟨b, t⟩⟩
      · simp [hseg] at hlen1
      · simp only [hseg, List.getElem_cons_zero] at h0
        rw [h0]
      · simp [hseg] at hlen1
    let τ := idStream.take i ++ [x₁, x₀] ++ idStream.drop (i + 2)
    have horig : idStream = idStream.take i ++ [x₀, x₁] ++ idStream.drop (i + 2) := by
      have : idStream.take (i + 2) = idStream.take i ++ [x₀, x₁] := by
        rw [hstep1, hstep0, List.append_assoc]; rfl
      rw [← this, List.take_append_drop]
    have hperm_τ : IsPermStream n τ := by
      rw [isPermStream_iff_perm]
      refine List.Perm.trans ?_ (isPermStream_iff_perm.mp hid_perm)
      rw [horig]
      exact List.Perm.append_right _ (List.Perm.append_left _ (List.Perm.swap x₀ x₁ []))
    have hst_τ : A.state τ = A.state idStream := by
      have hu0 : A.update (A.state (idStream.take i)) x₀ = A.state (idStream.take i) := by
        rw [← Algorithm.stateFrom_nil (q := A.update _ _), ← Algorithm.stateFrom_cons,
          ← Algorithm.state_append, ← hstep0, h01]
      have hu1 : A.update (A.state (idStream.take i)) x₁ = A.state (idStream.take i) := by
        rw [h01, ← Algorithm.stateFrom_nil (q := A.update _ _), ← Algorithm.stateFrom_cons,
          ← Algorithm.state_append, ← hstep1, ← h12, ← h01]
      have hmid : A.state (idStream.take i ++ [x₁, x₀]) = A.state (idStream.take (i + 2)) := by
        rw [Algorithm.state_append, Algorithm.stateFrom_cons, hu1, Algorithm.stateFrom_cons, hu0,
          Algorithm.stateFrom_nil, h01, h12]
      rw [show τ = (idStream.take i ++ [x₁, x₀]) ++ idStream.drop (i + 2) from rfl,
        Algorithm.state_append, hmid, ← Algorithm.state_append, List.take_append_drop]
    have hlen_t : (idStream.take i).length = i := List.length_take_of_le (by simp [idStream]; omega)
    have hlen_τ : τ.length = n := hperm_τ.length_eq
    have h21 : ContainsPattern (Fin.revPerm : Equiv.Perm (Fin 2)) τ := by
      rw [containsPattern_revPerm_iff]
      let gFun : Fin 2 → Fin τ.length := fun t ↦ if t = 0 then ⟨i, by omega⟩ else ⟨i + 1, by omega⟩
      have hg_strict : StrictMono gFun := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> (try exact absurd hab (by decide))
        change i < i + 1; omega
      let g : Fin 2 ↪o Fin τ.length := OrderEmbedding.ofStrictMono gFun hg_strict
      have hτ_eq : τ = idStream.take i ++ (x₁ :: x₀ :: idStream.drop (i + 2)) := by
        simp [τ, List.append_assoc]
      refine ⟨g, fun a b hab ↦ ?_⟩
      fin_cases a <;> fin_cases b <;> (try exact absurd hab (by decide))
      change τ[i + 1]'(by omega) < τ[i]'(by omega)
      simp only [hτ_eq, List.getElem_append_right (by omega : (idStream.take i).length ≤ i),
        List.getElem_append_right (by omega : (idStream.take i).length ≤ i + 1), hlen_t,
        Nat.sub_self, show i + 1 - i = 1 by omega, List.getElem_cons_zero, List.getElem_cons_succ]
      change i < i + 1
      omega
    exact hdiff_state τ hperm_τ h21 hst_τ
  -- 3. Combine the Davenport–Schinzel bound on `collapseAdj w` with `adjSet.card ≤ m`.
  let adjSet : Finset ℕ := (Finset.range (w.length - 1)).filter fun i ↦
    if hi : i + 1 < w.length then w[i]'(by omega) = w[i + 1]'hi else False
  have hadj_inj : Set.InjOn (fun i ↦ w[i]?.getD A.init) (adjSet : Set ℕ) := by
    intro i hi j hj heq
    have hi' := Finset.mem_filter.mp (Finset.mem_coe.mp hi)
    have hj' := Finset.mem_filter.mp (Finset.mem_coe.mp hj)
    have hilt : i + 1 < w.length := by simp only [Finset.mem_range] at hi'; omega
    have hjlt : j + 1 < w.length := by simp only [Finset.mem_range] at hj'; omega
    have hwi : w[i]'(by omega) = w[i + 1]'hilt := by simpa [hilt] using hi'.2
    have hwj : w[j]'(by omega) = w[j + 1]'hjlt := by simpa [hjlt] using hj'.2
    have hwij : w[i]'(by omega) = w[j]'(by omega) := by
      simpa [List.getElem?_eq_getElem (by omega : i < w.length),
        List.getElem?_eq_getElem (by omega : j < w.length)] using heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq' | hlt'
      · subst heq'
        exact hno_triple i (by omega)
          (by simpa [hw_get i (by omega), hw_get (i + 1) (by omega)] using hwi)
          (by simpa [hw_get (i + 1) (by omega), hw_get (i + 2) (by omega)] using hwj)
      · exact hno_cross i (i + 1) j (j + 1) (by omega) hlt' (by omega) (by omega)
          (by simpa [hw_get i (by omega), hw_get j (by omega)] using hwij)
          (by simpa [hw_get (i + 1) (by omega), hw_get (j + 1) (by omega)] using
            hwi.symm.trans (hwij.trans hwj))
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq' | hlt'
      · subst heq'
        exact hno_triple j (by omega)
          (by simpa [hw_get j (by omega), hw_get (j + 1) (by omega)] using hwj)
          (by simpa [hw_get (j + 1) (by omega), hw_get (j + 2) (by omega)] using hwi)
      · exact hno_cross j (j + 1) i (i + 1) (by omega) hlt' (by omega) (by omega)
          (by simpa [hw_get j (by omega), hw_get i (by omega)] using hwij.symm)
          (by simpa [hw_get (j + 1) (by omega), hw_get (i + 1) (by omega)] using
            hwj.symm.trans (hwij.symm.trans hwi))
  have hadj_le : adjSet.card ≤ m := by
    have h1 := Finset.card_le_univ (adjSet.image fun i ↦ w[i]?.getD A.init)
    rw [Finset.card_image_of_injOn hadj_inj, Fintype.card_fin] at h1
    exact h1
  have hcol_pos : 0 < (collapseAdj w).length := by
    rcases hw_cons : w with _ | ⟨a, xs⟩
    · simp [hw_cons] at hw_len
    · obtain ⟨ys, hys⟩ := collapseAdj_head_eq a xs
      simp [hys]
  have hds := davenport_schinzel_order_two_bound (collapseAdj w).length (collapseAdj w) rfl
    hcol_pos (avoidsABAB_sublist (collapseAdj_sublist w) hw_abab) (collapseAdj_noAdjEq w)
  have hcard_le : (collapseAdj w).toFinset.card ≤ m := by
    have h1 := Finset.card_le_univ (collapseAdj w).toFinset
    simpa using h1
  have hsum : (collapseAdj w).length + adjSet.card = w.length :=
    collapseAdj_length_add_adjCount w
  omega

/-- Lemma `p:lb-mon2` (`main.tex:436`): for any monotone permutation $\pi$ of length $k \ge 2$
and any $n, b \in \mathbb{N}$, if $\pi\text{-}\mathrm{PPM}_n$ is 1-pass solvable in $b$ bits then
$n + 4 \le k + 3 \cdot 2^b$ (equivalently $n - (k - 2) + 2 \le 3 \cdot 2^b$). -/
theorem monotone_lb_ge_two {k n b : ℕ} {π : Equiv.Perm (Fin k)} (hmon : IsMonotone π)
    (hk : 2 ≤ k) (hsol : SolvableInSpace (ppmProblem π n) 1 b) :
    n + 4 ≤ k + 3 * 2 ^ b := by
  by_cases hnk : n < k - 2
  · have h2b : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by decide)
    omega
  · push Not at hnk
    -- Reduce to `π = Fin.revPerm` via complement.
    have hrev : SolvableInSpace (ppmProblem (Fin.revPerm : Equiv.Perm (Fin k)) n) 1 b := by
      rcases isMonotone_eq_iff π |>.mp hmon with rfl | rfl
      · rw [show (Fin.revPerm : Equiv.Perm (Fin k)) = permComplement 1 by
          ext i; simp [permComplement_apply]]
        exact (solvableInSpace_complement_ppm_iff 1).mpr hsol
      · exact hsol
    set d := k - 2
    set t := n - d
    have htd : t + d = n := by omega
    -- Reduce `21-PPM_t` to `(k ... 1)-PPM_n` by prepending the `d` largest elements in decreasing
    -- order `[n - 1, ..., t]`.
    let pref : List (Fin n) :=
      ((List.finRange d).map fun j ↦ (⟨t + j.val, by omega⟩ : Fin n)).reverse
    have hpref_len : pref.length = d := by simp [pref]
    have hpref_anti : ∀ a b : ℕ, (ha : a < d) → (hb : b < d) → a < b →
        pref[b]'(by omega) < pref[a]'(by omega) := by
      intro a b ha hb hab
      simp only [pref, List.getElem_reverse, List.length_map, List.length_finRange,
        List.getElem_map, List.getElem_finRange]
      change t + (d - 1 - b) < t + (d - 1 - a)
      omega
    have hpref_ge : ∀ x ∈ pref, t ≤ x.val := by
      intro x hx
      simp only [pref, List.mem_reverse, List.mem_map, List.mem_finRange, true_and] at hx
      rcases hx with ⟨j, rfl⟩
      change t ≤ t + j.val
      omega
    let emb : Fin t ↪o Fin n := Fin.castLEOrderEmb (by omega : t ≤ n)
    have hcomb_perm : ∀ τ : List (Fin t), IsPermStream t τ →
        IsPermStream n (pref ++ τ.map emb) := by
      intro τ hτ
      rw [isPermStream_iff_nodup_length]
      refine ⟨List.nodup_append.mpr ⟨?_,
        (isSeqStream_iff_nodup.mp hτ.isSeqStream).map emb.injective, ?_⟩,
        by simp [hpref_len, hτ.length_eq]; omega⟩
      · exact List.nodup_reverse.mpr
          (List.Nodup.map (f := fun j : Fin d ↦ (⟨t + j.val, by omega⟩ : Fin n))
            (fun a b h ↦ Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
            (List.nodup_finRange d))
      · intro x hx y hy hxy
        have hx' := hpref_ge x hx
        rcases List.mem_map.mp hy with ⟨u, -, rfl⟩
        have hy' : (emb u).val < t := u.isLt
        have : x.val = (emb u).val := congrArg Fin.val hxy
        omega
    have hcomb_pat : ∀ τ : List (Fin t),
        ContainsPattern (Fin.revPerm : Equiv.Perm (Fin k)) (pref ++ τ.map emb) ↔
          ContainsPattern (Fin.revPerm : Equiv.Perm (Fin 2)) τ := by
      intro τ
      rw [containsPattern_revPerm_iff, containsPattern_revPerm_iff]
      constructor
      · rintro ⟨f, hanti⟩
        have hfd : d ≤ (f ⟨d, by omega⟩).val := by
          have hstep : ∀ j : ℕ, (hj : j ≤ d) → j ≤ (f ⟨j, by omega⟩).val := by
            intro j hj
            induction j with
            | zero => exact Nat.zero_le _
            | succ j ih =>
              have hlt : (f ⟨j, by omega⟩).val < (f ⟨j + 1, by omega⟩).val :=
                f.strictMono (by change j < j + 1; omega)
              have := ih (by omega)
              omega
          exact hstep d le_rfl
        have hlt1 : (f ⟨d, by omega⟩).val < (f ⟨d + 1, by omega⟩).val :=
          f.strictMono (by change d < d + 1; omega)
        have hlen_c : (pref ++ τ.map emb).length = d + τ.length := by simp [hpref_len]
        have hf0_lt : (f ⟨d, by omega⟩).val - d < τ.length := by
          have := (f ⟨d, by omega⟩).isLt; omega
        have hf1_lt : (f ⟨d + 1, by omega⟩).val - d < τ.length := by
          have := (f ⟨d + 1, by omega⟩).isLt; omega
        let gFun : Fin 2 → Fin τ.length := fun r ↦
          if r = 0 then ⟨(f ⟨d, by omega⟩).val - d, hf0_lt⟩
          else ⟨(f ⟨d + 1, by omega⟩).val - d, hf1_lt⟩
        have hg_strict : StrictMono gFun := by
          intro a b hab
          fin_cases a <;> fin_cases b <;> (try exact absurd hab (by decide))
          change (f ⟨d, by omega⟩).val - d < (f ⟨d + 1, by omega⟩).val - d
          omega
        refine ⟨OrderEmbedding.ofStrictMono gFun hg_strict, fun a b hab ↦ ?_⟩
        fin_cases a <;> fin_cases b <;> (try exact absurd hab (by decide))
        have hdec := hanti (show (⟨d, by omega⟩ : Fin k) < ⟨d + 1, by omega⟩ by
          change d < d + 1; omega)
        have hge0 : pref.length ≤ (f ⟨d, by omega⟩).val := by omega
        have hge1 : pref.length ≤ (f ⟨d + 1, by omega⟩).val := by omega
        simp only [Fin.getElem_fin] at hdec
        rw [List.getElem_append_right hge0, List.getElem_append_right hge1] at hdec
        simp only [hpref_len, List.getElem_map, emb.lt_iff_lt] at hdec
        exact hdec
      · rintro ⟨f, hanti⟩
        have hlen_c : (pref ++ τ.map emb).length = d + τ.length := by simp [hpref_len]
        let gFun : Fin k → Fin (pref ++ τ.map emb).length := fun i ↦
          if hi : i.val < d then ⟨i.val, by omega⟩
          else ⟨d + (f ⟨i.val - d, by omega⟩).val, by
            have := (f ⟨i.val - d, by omega⟩).isLt; omega⟩
        have hg_strict : StrictMono gFun := by
          intro a b hab
          have hab' : a.val < b.val := hab
          by_cases ha : a.val < d <;> by_cases hb : b.val < d
          · simp only [gFun, ha, hb, ↓reduceDIte]; exact hab'
          · simp only [gFun, ha, hb, ↓reduceDIte]
            change a.val < d + (f ⟨b.val - d, by omega⟩).val; omega
          · omega
          · simp only [gFun, ha, hb, ↓reduceDIte]
            change d + (f ⟨a.val - d, by omega⟩).val < d + (f ⟨b.val - d, by omega⟩).val
            exact Nat.add_lt_add_left (f.strictMono (by change a.val - d < b.val - d; omega)) d
        let g : Fin k ↪o Fin (pref ++ τ.map emb).length :=
          OrderEmbedding.ofStrictMono gFun hg_strict
        have hg : ∀ i, g i = gFun i := fun _ ↦ rfl
        refine ⟨g, fun a b hab ↦ ?_⟩
        have hab' : a.val < b.val := hab
        by_cases ha : a.val < d <;> by_cases hb : b.val < d
        · have hla : a.val < pref.length := by omega
          have hlb : b.val < pref.length := by omega
          simp only [Fin.getElem_fin, hg, gFun, ha, hb, ↓reduceDIte]
          rw [List.getElem_append_left hla, List.getElem_append_left hlb]
          exact hpref_anti a.val b.val ha hb hab'
        · have hla : a.val < pref.length := by omega
          have hgeb : pref.length ≤ d + (f ⟨b.val - d, by omega⟩).val := by omega
          simp only [Fin.getElem_fin, hg, gFun, ha, hb, ↓reduceDIte]
          rw [List.getElem_append_left hla, List.getElem_append_right hgeb]
          simp only [hpref_len, Nat.add_sub_cancel_left, List.getElem_map]
          have h1 : t ≤ (pref[a.val]'(by omega)).val := hpref_ge _ (List.getElem_mem _)
          have h2 : (emb (τ[f ⟨b.val - d, by omega⟩])).val < t := (τ[f ⟨b.val - d, by omega⟩]).isLt
          exact Fin.mk_lt_mk.mpr (lt_of_lt_of_le h2 h1)
        · omega
        · have hgea : pref.length ≤ d + (f ⟨a.val - d, by omega⟩).val := by omega
          have hgeb : pref.length ≤ d + (f ⟨b.val - d, by omega⟩).val := by omega
          simp only [Fin.getElem_fin, hg, gFun, ha, hb, ↓reduceDIte]
          rw [List.getElem_append_right hgea, List.getElem_append_right hgeb]
          simp only [hpref_len, Nat.add_sub_cancel_left, List.getElem_map, emb.lt_iff_lt]
          exact hanti (by change a.val - d < b.val - d; omega)
    rcases solvableInSpace_iff.mp hrev with ⟨m, A, hm, hA⟩
    let B : Algorithm (Fin m) (Fin t) Bool :=
      { init := A.stateFrom A.init pref
        update := fun q v ↦ A.update q (emb v)
        output := A.output }
    have hst : ∀ (q : Fin m) (s : List (Fin t)),
        B.stateFrom q s = A.stateFrom q (s.map emb) := by
      intro q s
      induction s generalizing q with
      | nil => rfl
      | cons a s ih => exact ih (A.update q (emb a))
    have hB : SolvesInPasses B 1 (ppmProblem (Fin.revPerm : Equiv.Perm (Fin 2)) t) := by
      refine solvesInPasses_iff.mpr fun τ hτ ↦ ?_
      have hτ' : IsPermStream t τ := mem_ppmProblem_domain.mp hτ
      have hrun : B.run (repeatStream 1 τ) = A.run (repeatStream 1 (pref ++ τ.map emb)) := by
        rw [repeatStream_one, repeatStream_one, Algorithm.run, Algorithm.state, Algorithm.run,
          Algorithm.state, show B.init = A.stateFrom A.init pref from rfl, hst,
          Algorithm.stateFrom_append]
      rw [hrun, solvesInPasses_iff.mp hA _ (mem_ppmProblem_domain.mpr (hcomb_perm τ hτ')),
        mem_ppmProblem_yes, mem_ppmProblem_yes]
      simp only [hτ', hcomb_perm τ hτ', true_and, hcomb_pat τ]
    have hlb := rev2_ppm_state_lb B hB
    omega

end Papers.arxiv_2507_11291

