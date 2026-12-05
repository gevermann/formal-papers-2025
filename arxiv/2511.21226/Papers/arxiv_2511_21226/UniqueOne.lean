module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathieu Hoyrup, "Local generation of
   languages", arXiv:2511.21226 (v1), https://arxiv.org/abs/2511.21226v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_21226.Defs
public import Papers.arxiv_2511_21226.Structural
public import Papers.arxiv_2511_21226.Irreducible
public import Papers.arxiv_2511_21226.Join
public import Papers.arxiv_2511_21226.SimpleLanguages
public import Papers.arxiv_2511_21226.UpwardsClosed

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases

/-!
# Languages with a Unique Occurrence of `1`

Formalization of Section 4.1 of `arXiv:2511.21226v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2511_21226.uniqueOneLang`: the language `U_n` of length-`n` binary words
  with exactly one `true` coordinate.
- `Papers.arxiv_2511_21226.generates_uniqueOneLang_one`,
  `Papers.arxiv_2511_21226.minimalGen_uniqueOneLang_one_iff`,
  `Papers.arxiv_2511_21226.generates_uniqueOneLang_two_iff`: small cases `n = 1, 2`.
- `Papers.arxiv_2511_21226.generates_uniqueOneLang_three_iff`,
  `Papers.arxiv_2511_21226.exists_triangle_mem_of_generates_uniqueOneLang`: triangle
  necessity for `3 ≤ n` (`prop_unique_triangle`).
- `Papers.arxiv_2511_21226.starCompleteComplex`,
  `Papers.arxiv_2511_21226.minimalGen_starCompleteComplex_uniqueOneLang`: star-complete
  complexes `K_a = {a} ⋆ C_{I_n \ {a}}` are minimal generating complexes for `U_n`.
- `Papers.arxiv_2511_21226.exists_triangle_abc_or_ade`,
  `Papers.arxiv_2511_21226.minimalGen_uniqueOneLang_le_five_iff`: complete classification of
  minimal generating complexes of `U_n` for `3 ≤ n ≤ 5` (`lem_abc_ade`, `prop_unique_5`).

## Source correspondence

- `finite.tex:931-937` (Definition of `U_n` and `n = 1, 2`): `uniqueOneLang`,
  `mem_uniqueOneLang_iff`, `generates_uniqueOneLang_one`, `minimalGen_uniqueOneLang_one_iff`,
  `isIrreducibleLang_uniqueOneLang_two`, `generates_uniqueOneLang_two_iff`.
- `finite.tex:939-957`: `generates_uniqueOneLang_three_iff`,
  `exists_triangle_mem_of_generates_uniqueOneLang`.
- `finite.tex:961-970` (Star-complete minimal family `K_a`): `starCompleteComplex`,
  `mem_starCompleteComplex_iff`, `minimalGen_starCompleteComplex_uniqueOneLang`.
- `finite.tex:975-1024`:
  `exists_triangle_abc_or_ade`, `minimalGen_uniqueOneLang_le_five_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_21226

open Finset Set SimpleGraph

section DefinitionsAndSmallCases

/-- The language `U_n` of length-`n` binary words containing a unique occurrence of `true`. -/
def uniqueOneLang (n : ℕ) : Set (Fin n → Bool) :=
  {x | (Finset.univ.filter fun i => x i = true).card = 1}

@[simp]
theorem mem_uniqueOneLang_iff (n : ℕ) (x : Fin n → Bool) :
    x ∈ uniqueOneLang n ↔ (Finset.univ.filter fun i => x i = true).card = 1 :=
  Iff.rfl

private theorem mem_preTop_uniqueOne_iff {ι : Type*} {σ : Finset ι} :
    σ ∈ (⊤ : PreAbstractSimplicialComplex ι) ↔ σ.Nonempty := by
  rw [← AbstractSimplicialComplex.top_toPreAbstractSimplicialComplex,
    AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    TauCeti.AbstractSimplicialComplex.mem_top_iff]

private theorem triple_perm_cab {α : Type*} [DecidableEq α] (a b c : α) :
    ({c, a, b} : Finset α) = {a, b, c} := by
  ext i; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private theorem triple_perm_bac {α : Type*} [DecidableEq α] (a b c : α) :
    ({b, a, c} : Finset α) = {a, b, c} := by
  ext i; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private theorem triple_perm_bca {α : Type*} [DecidableEq α] (a b c : α) :
    ({b, c, a} : Finset α) = {a, b, c} := by
  ext i; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private theorem triple_perm_cba {α : Type*} [DecidableEq α] (a b c : α) :
    ({c, b, a} : Finset α) = {a, b, c} := by
  ext i; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private def unitWord (n : ℕ) (i : Fin n) : Fin n → Bool :=
  fun j => decide (j = i)

private theorem unitWord_mem_uniqueOneLang {n : ℕ} (i : Fin n) :
    unitWord n i ∈ uniqueOneLang n := by
  rw [mem_uniqueOneLang_iff]
  have hfilt : (Finset.univ.filter fun j : Fin n => unitWord n i j = true) = {i} := by
    ext j
    simp [unitWord]
  rw [hfilt, Finset.card_singleton]

private theorem eq_of_true_of_mem_uniqueOneLang {n : ℕ} {x : Fin n → Bool}
    (hx : x ∈ uniqueOneLang n) {i j : Fin n} (hi : x i = true) (hj : x j = true) :
    i = j := by
  rw [mem_uniqueOneLang_iff] at hx
  exact Finset.card_le_one.mp hx.le i (by simp [hi]) j (by simp [hj])

private theorem eq_false_of_ne_of_true_mem_uniqueOneLang {n : ℕ} {x : Fin n → Bool}
    (hx : x ∈ uniqueOneLang n) {i j : Fin n} (hi : x i = true) (hji : j ≠ i) :
    x j = false := by
  cases hj : x j with
  | false => rfl
  | true => exact absurd (eq_of_true_of_mem_uniqueOneLang hx hj hi) hji

private theorem all_false_notMem_uniqueOneLang {n : ℕ} :
    (fun _ : Fin n => false) ∉ uniqueOneLang n := by
  simp [mem_uniqueOneLang_iff]

private theorem eq_unitWord_of_mem_uniqueOneLang {n : ℕ} {x : Fin n → Bool}
    (hx : x ∈ uniqueOneLang n) : ∃ i : Fin n, x = unitWord n i := by
  rw [mem_uniqueOneLang_iff, Finset.card_eq_one] at hx
  rcases hx with ⟨i, hi⟩
  refine ⟨i, funext fun j => ?_⟩
  have hmem : ∀ k : Fin n, x k = true ↔ k = i := fun k => by
    have := Finset.ext_iff.mp hi k
    simpa using this
  by_cases hji : j = i
  · subst hji; simp [unitWord, (hmem j).mpr rfl]
  · cases hxj : x j with
    | false => simp [unitWord, hji]
    | true => exact absurd ((hmem j).mp hxj) hji

/-- For `n = 1`, every complex generates `uniqueOneLang 1` (which is a singleton language). -/
theorem generates_uniqueOneLang_one (K : PreAbstractSimplicialComplex (Fin 1)) :
    Generates K (uniqueOneLang 1) := by
  have heq : uniqueOneLang 1 = {fun _ : Fin 1 => true} := by
    ext x
    rw [Set.mem_singleton_iff]
    constructor
    · intro hx
      rcases eq_unitWord_of_mem_uniqueOneLang hx with ⟨i, rfl⟩
      funext j
      have hij : j = i := Subsingleton.elim j i
      simp [unitWord, hij]
    · rintro rfl
      have h : (fun _ : Fin 1 => true) = unitWord 1 0 := by
        funext j; simp [unitWord, Subsingleton.elim j 0]
      rw [h]
      exact unitWord_mem_uniqueOneLang 0
  rw [heq]
  exact (generates_singleton (fun _ : Fin 1 => true)).mono bot_le

/-- For `n = 1`, the empty complex `⊥` is the unique minimal complex generating
`uniqueOneLang 1`. -/
theorem minimalGen_uniqueOneLang_one_iff (K : PreAbstractSimplicialComplex (Fin 1)) :
    MinimalGen K (uniqueOneLang 1) ↔ K = ⊥ := by
  rw [minimalGen_iff]
  constructor
  · rintro ⟨_, hmin⟩
    exact (hmin ⊥ (generates_uniqueOneLang_one ⊥) bot_le).symm
  · rintro rfl
    exact ⟨generates_uniqueOneLang_one ⊥, fun K' _ hle => le_antisymm hle bot_le⟩

/-- The language `uniqueOneLang 2 = {01, 10}` is irreducible. -/
theorem isIrreducibleLang_uniqueOneLang_two : IsIrreducibleLang (uniqueOneLang 2) := by
  rw [isIrreducibleLang_iff]
  rintro ⟨I₀, I₁, hpart, hprod⟩
  rw [isPartition_iff] at hpart
  rcases hpart with ⟨hdisj, _, ⟨a, ha⟩, ⟨b, hb⟩⟩
  have hab : a ≠ b := fun h => hdisj.le_bot ⟨ha, h ▸ hb⟩
  have h0mem : unitWord 2 a ∘ Subtype.val ∈ projLang I₀ (uniqueOneLang 2) :=
    (mem_projLang_iff _ _ _).mpr ⟨unitWord 2 a, unitWord_mem_uniqueOneLang a, rfl⟩
  have h1mem : unitWord 2 b ∘ Subtype.val ∈ projLang I₁ (uniqueOneLang 2) :=
    (mem_projLang_iff _ _ _).mpr ⟨unitWord 2 b, unitWord_mem_uniqueOneLang b, rfl⟩
  rcases hprod _ h0mem _ h1mem with ⟨x, hx, hx0, hx1⟩
  have hxa : x a = true := by
    have := congrFun hx0 ⟨a, ha⟩
    simpa [unitWord] using this
  have hxb : x b = true := by
    have := congrFun hx1 ⟨b, hb⟩
    simpa [unitWord] using this
  exact hab (eq_of_true_of_mem_uniqueOneLang hx hxa hxb)

/-- For `n = 2`, the only complex generating `uniqueOneLang 2` is the full complex `⊤`. -/
theorem generates_uniqueOneLang_two_iff (K : PreAbstractSimplicialComplex (Fin 2)) :
    Generates K (uniqueOneLang 2) ↔ K = ⊤ := by
  constructor
  · intro hgen
    have hconn : IsConnectedComplex K :=
      (isIrreducibleLang_iff_forall_generates_isConnected (uniqueOneLang 2)).mp
        isIrreducibleLang_uniqueOneLang_two K hgen
    have hGconn : K.oneSkeleton.Connected :=
      (isConnectedComplex_iff_oneSkeleton_connected K).mp hconn
    rcases hGconn 0 1 with ⟨p⟩
    have hadj : K.oneSkeleton.Adj 0 p.snd :=
      p.adj_snd (Walk.not_nil_of_ne (by decide : (0 : Fin 2) ≠ 1))
    have hsnd : p.snd = 1 := by
      have hne : (0 : Fin 2) ≠ p.snd := hadj.ne
      generalize p.snd = v at hne ⊢
      fin_cases v
      · exact absurd rfl hne
      · rfl
    have hedge : ({0, 1} : Finset (Fin 2)) ∈ K := by
      have hpair := (PreAbstractSimplicialComplex.oneSkeleton_adj.mp hadj).2
      rwa [hsnd] at hpair
    refine eq_top_iff.mpr fun S hS => ?_
    change S ∈ (⊤ : PreAbstractSimplicialComplex (Fin 2)) at hS
    rw [mem_preTop_uniqueOne_iff] at hS
    have hsub : S ⊆ ({0, 1} : Finset (Fin 2)) := fun i _ => by
      fin_cases i <;> simp
    exact (K.isRelLowerSet_faces hedge).2 hsub hS
  · rintro rfl
    exact generates_top _

end DefinitionsAndSmallCases

section TriangleNecessity

private theorem eq_false_of_agree_inter {n : ℕ} {B J : Type} [Fintype J]
    {f : (J → B) → (Fin n → Bool)} (hf : GeneratesFun f (uniqueOneLang n))
    {i k : Fin n} (hik : k ≠ i) {x z : J → B} (hxi : f x i = true)
    (hagree : ∀ j : J, j ∈ inputWindow f i → j ∈ inputWindow f k → z j = x j) :
    f z k = false := by
  classical
  let y : J → B := fun j => if j ∈ inputWindow f i then x j else z j
  have hyi : f y i = true := by
    have hdet := (determines_iff f i _).mp (determines_inputWindow f i) y x fun j hj => by
      simp [y, Finset.mem_coe.mp hj]
    exact hdet.trans hxi
  have hyL : f y ∈ uniqueOneLang n := by
    rw [generatesFun_iff] at hf
    exact hf ▸ Set.mem_range_self y
  have hyk : f y k = false := eq_false_of_ne_of_true_mem_uniqueOneLang hyL hyi hik
  have hzk : f z k = f y k :=
    (determines_iff f k _).mp (determines_inputWindow f k) z y fun j hj => by
      dsimp only [y]
      split_ifs with hji
      · exact hagree j hji (Finset.mem_coe.mp hj)
      · rfl
  exact hzk.trans hyk

/-- For `n = 3`, the only complex generating `uniqueOneLang 3` is the full triangle `⊤`. -/
theorem generates_uniqueOneLang_three_iff (K : PreAbstractSimplicialComplex (Fin 3)) :
    Generates K (uniqueOneLang 3) ↔ K = ⊤ := by
  classical
  constructor
  · intro hgen
    have htri : ({0, 1, 2} : Finset (Fin 3)) ∈ K := by
      by_contra hnot
      rw [generates_iff] at hgen
      rcases hgen with ⟨B, J, _, _, f, hf, hK⟩
      have hno : ∀ j : J, ¬(j ∈ inputWindow f 0 ∧ j ∈ inputWindow f 1 ∧ j ∈ inputWindow f 2) := by
        intro j ⟨h0, h1, h2⟩
        apply hnot
        apply hK
        change ({0, 1, 2} : Finset (Fin 3)) ∈ commComplex f
        rw [mem_commComplex_iff]
        refine ⟨by simp, j, (mem_jointInputWindow_iff f _ j).mpr fun i hi => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;> assumption
      have hreach : ∀ i : Fin 3, ∃ x : J → B, f x i = true := fun i => by
        have hmem : unitWord 3 i ∈ Set.range f := by
          rw [generatesFun_iff] at hf
          exact hf.symm ▸ unitWord_mem_uniqueOneLang i
        rcases hmem with ⟨x, hx⟩
        exact ⟨x, by simp [hx, unitWord]⟩
      rcases hreach 0 with ⟨x₀, hx₀⟩
      rcases hreach 1 with ⟨x₁, hx₁⟩
      rcases hreach 2 with ⟨x₂, hx₂⟩
      let z : J → B := fun j =>
        if j ∈ inputWindow f 0 ∧ j ∈ inputWindow f 1 then x₀ j
        else if j ∈ inputWindow f 1 ∧ j ∈ inputWindow f 2 then x₁ j
        else if j ∈ inputWindow f 2 ∧ j ∈ inputWindow f 0 then x₂ j
        else x₀ j
      have hz1 : f z 1 = false :=
        eq_false_of_agree_inter hf (by decide : (1 : Fin 3) ≠ 0) hx₀ fun j h0 h1 => by
          simp [z, h0, h1]
      have hz2 : f z 2 = false :=
        eq_false_of_agree_inter hf (by decide : (2 : Fin 3) ≠ 1) hx₁ fun j h1 h2 => by
          have h0 : j ∉ inputWindow f 0 := fun h0 => hno j ⟨h0, h1, h2⟩
          simp [z, h0, h1, h2]
      have hz0 : f z 0 = false :=
        eq_false_of_agree_inter hf (by decide : (0 : Fin 3) ≠ 2) hx₂ fun j h2 h0 => by
          have h1 : j ∉ inputWindow f 1 := fun h1 => hno j ⟨h0, h1, h2⟩
          simp [z, h0, h1, h2]
      have hzf : f z = fun _ => false := by
        funext i
        fin_cases i
        · exact hz0
        · exact hz1
        · exact hz2
      have hzL : f z ∈ uniqueOneLang 3 := by
        rw [generatesFun_iff] at hf
        exact hf ▸ Set.mem_range_self z
      rw [hzf] at hzL
      exact all_false_notMem_uniqueOneLang hzL
    refine eq_top_iff.mpr fun S hS => ?_
    change S ∈ (⊤ : PreAbstractSimplicialComplex (Fin 3)) at hS
    rw [mem_preTop_uniqueOne_iff] at hS
    have hsub : S ⊆ ({0, 1, 2} : Finset (Fin 3)) := fun i _ => by
      fin_cases i <;> simp
    exact (K.isRelLowerSet_faces htri).2 hsub hS
  · rintro rfl
    exact generates_top _

/-- For `3 ≤ n`, if `K` generates `uniqueOneLang n`, then every pair of distinct vertices lies
in a triangle of `K`. -/
theorem exists_triangle_mem_of_generates_uniqueOneLang {n : ℕ} (hn : 3 ≤ n)
    {K : PreAbstractSimplicialComplex (Fin n)} (hgen : Generates K (uniqueOneLang n))
    (a b : Fin n) (hab : a ≠ b) :
    ∃ c : Fin n, c ≠ a ∧ c ≠ b ∧ ({a, b, c} : Finset (Fin n)) ∈ K := by
  classical
  let g : (Fin n → Bool) → (Fin 3 → Bool) := fun x k =>
    match k with
    | 0 => x a
    | 1 => x b
    | 2 => decide (∃ i : Fin n, i ≠ a ∧ i ≠ b ∧ x i = true)
  have hrem_ne : ((Finset.univ.erase a).erase b).Nonempty := by
    have hcard : 0 < ((Finset.univ.erase a).erase b).card := by
      have ha : a ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ a
      have hb : b ∈ (Finset.univ.erase a : Finset (Fin n)) :=
        Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
      rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha, Finset.card_univ,
        Fintype.card_fin]
      omega
    exact Finset.card_pos.mp hcard
  have himg : g '' uniqueOneLang n = uniqueOneLang 3 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases eq_unitWord_of_mem_uniqueOneLang hx with ⟨i, rfl⟩
      by_cases hia : i = a
      · subst hia
        have hg : g (unitWord n i) = unitWord 3 0 := by
          funext k
          fin_cases k
          · simp [g, unitWord]
          · simp [g, unitWord, hab.symm]
          · simp [g, unitWord]
        rw [hg]
        exact unitWord_mem_uniqueOneLang 0
      · by_cases hib : i = b
        · subst hib
          have hg : g (unitWord n i) = unitWord 3 1 := by
            funext k
            fin_cases k
            · simp [g, unitWord, hab]
            · simp [g, unitWord]
            · simp [g, unitWord]
          rw [hg]
          exact unitWord_mem_uniqueOneLang 1
        · have hg : g (unitWord n i) = unitWord 3 2 := by
            funext k
            fin_cases k
            · simp [g, unitWord, Ne.symm hia]
            · simp [g, unitWord, Ne.symm hib]
            · simp [g, unitWord, hia, hib]
          rw [hg]
          exact unitWord_mem_uniqueOneLang 2
    · intro hy
      rcases eq_unitWord_of_mem_uniqueOneLang hy with ⟨k, rfl⟩
      fin_cases k
      · refine ⟨unitWord n a, unitWord_mem_uniqueOneLang a, funext fun j => ?_⟩
        fin_cases j
        · simp [g, unitWord]
        · simp [g, unitWord, hab.symm]
        · simp [g, unitWord]
      · refine ⟨unitWord n b, unitWord_mem_uniqueOneLang b, funext fun j => ?_⟩
        fin_cases j
        · simp [g, unitWord, hab]
        · simp [g, unitWord]
        · simp [g, unitWord]
      · rcases hrem_ne with ⟨c₀, hc₀⟩
        have hc₀b : c₀ ≠ b := (Finset.mem_erase.mp hc₀).1
        have hc₀a : c₀ ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc₀).2).1
        refine ⟨unitWord n c₀, unitWord_mem_uniqueOneLang c₀, funext fun j => ?_⟩
        fin_cases j
        · simp [g, unitWord, Ne.symm hc₀a]
        · simp [g, unitWord, Ne.symm hc₀b]
        · simp only [g, unitWord, decide_true, decide_eq_true_eq]
          exact ⟨c₀, hc₀a, hc₀b, rfl⟩
  have hgen3 : Generates (mapComplex g K) (uniqueOneLang 3) := by
    rw [← himg]
    exact hgen.comp_image g
  have htop : mapComplex g K = ⊤ := (generates_uniqueOneLang_three_iff _).mp hgen3
  have htri : ({0, 1, 2} : Finset (Fin 3)) ∈ mapComplex g K := by
    rw [htop, mem_preTop_uniqueOne_iff]
    simp
  rcases (mem_mapComplex_iff g K _).mp htri with ⟨_, S, hSK, hsub⟩
  have hwin0 : inputWindow g 0 ⊆ {a} :=
    inputWindow_subset_of_determines ((determines_iff g 0 _).mpr fun x y hxy =>
      hxy a (by simp))
  have hwin1 : inputWindow g 1 ⊆ {b} :=
    inputWindow_subset_of_determines ((determines_iff g 1 _).mpr fun x y hxy =>
      hxy b (by simp))
  have hwin2_a : a ∉ inputWindow g 2 := by
    rw [mem_inputWindow_iff_exists_diff]
    rintro ⟨x, y, hxy, hne⟩
    apply hne
    simp only [g]
    congr 1
    exact propext ⟨fun ⟨i, hia, hib, hxi⟩ => ⟨i, hia, hib, (hxy i hia).symm.trans hxi⟩,
      fun ⟨i, hia, hib, hyi⟩ => ⟨i, hia, hib, (hxy i hia).trans hyi⟩⟩
  have hwin2_b : b ∉ inputWindow g 2 := by
    rw [mem_inputWindow_iff_exists_diff]
    rintro ⟨x, y, hxy, hne⟩
    apply hne
    simp only [g]
    congr 1
    exact propext ⟨fun ⟨i, hia, hib, hxi⟩ => ⟨i, hia, hib, (hxy i hib).symm.trans hxi⟩,
      fun ⟨i, hia, hib, hyi⟩ => ⟨i, hia, hib, (hxy i hib).trans hyi⟩⟩
  have haS : a ∈ S := by
    have h0 := hsub (by simp : (0 : Fin 3) ∈ ({0, 1, 2} : Finset (Fin 3)))
    rcases Finset.mem_biUnion.mp h0 with ⟨i, hiS, hi0⟩
    rw [mem_dualWindow_iff] at hi0
    have hia : i = a := Finset.mem_singleton.mp (hwin0 hi0)
    rwa [← hia]
  have hbS : b ∈ S := by
    have h1 := hsub (by simp : (1 : Fin 3) ∈ ({0, 1, 2} : Finset (Fin 3)))
    rcases Finset.mem_biUnion.mp h1 with ⟨i, hiS, hi1⟩
    rw [mem_dualWindow_iff] at hi1
    have hib : i = b := Finset.mem_singleton.mp (hwin1 hi1)
    rwa [← hib]
  have hcS : ∃ c ∈ S, c ≠ a ∧ c ≠ b := by
    have h2 := hsub (by simp : (2 : Fin 3) ∈ ({0, 1, 2} : Finset (Fin 3)))
    rcases Finset.mem_biUnion.mp h2 with ⟨c, hcS, hc2⟩
    rw [mem_dualWindow_iff] at hc2
    exact ⟨c, hcS, fun h => hwin2_a (h ▸ hc2), fun h => hwin2_b (h ▸ hc2)⟩
  rcases hcS with ⟨c, hcS, hca, hcb⟩
  refine ⟨c, hca, hcb, (K.isRelLowerSet_faces hSK).2 ?_ (by simp)⟩
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl <;> assumption

end TriangleNecessity

section StarCompleteFamily

/-- The star-complete complex `K_a = {a} ⋆ C_{I_n \ {a}}` consisting of all triangles containing
vertex `a` (and their nonempty faces). -/
def starCompleteComplex {n : ℕ} (a : Fin n) : PreAbstractSimplicialComplex (Fin n) :=
  coneJoin ({a}ᶜ : Set (Fin n)) (graphComplex (⊤ : SimpleGraph ({a}ᶜ : Set (Fin n))))

@[simp]
theorem mem_starCompleteComplex_iff {n : ℕ} (a : Fin n) (S : Finset (Fin n)) :
    S ∈ starCompleteComplex a ↔ S.Nonempty ∧ (S.erase a).card ≤ 2 := by
  classical
  rw [starCompleteComplex, mem_coneJoin_iff]
  refine and_congr_right fun _ => ?_
  let σ₀ : Finset ({a}ᶜ : Set (Fin n)) := S.subtype (· ∈ ({a}ᶜ : Set (Fin n)))
  have hσ₀_iff : ∀ j : ({a}ᶜ : Set (Fin n)), j ∈ σ₀ ↔ j.1 ∈ S := fun _ => Finset.mem_subtype
  have hcard_eq : σ₀.card = (S.erase a).card := by
    have himg : σ₀.map (Function.Embedding.subtype (· ∈ ({a}ᶜ : Set (Fin n)))) = S.erase a := by
      ext i
      simp only [σ₀, Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype,
        Finset.mem_erase]
      constructor
      · rintro ⟨j, hjS, rfl⟩
        exact ⟨j.2, hjS⟩
      · rintro ⟨hia, hiS⟩
        exact ⟨⟨i, hia⟩, hiS, rfl⟩
    rw [← himg, Finset.card_map]
  constructor
  · intro h
    by_cases hne : σ₀.Nonempty
    · have hmem := h σ₀ hσ₀_iff hne
      rw [mem_graphComplex_iff] at hmem
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have : (S.erase a).card = 0 := by rw [← hcard_eq, hne, Finset.card_empty]
      omega
  · intro hle σ hσ hσne
    have hσeq : σ = σ₀ := by
      ext j
      rw [hσ j, hσ₀_iff j]
    subst hσeq
    rw [mem_graphComplex_iff]
    refine ⟨hσne, ?_, by omega⟩
    intro u _ v _ huv
    exact huv

private theorem starCompleteComplex_le_of_triangles {n : ℕ} (hn : 3 ≤ n) (a : Fin n)
    {K : PreAbstractSimplicialComplex (Fin n)}
    (htri : ∀ b c : Fin n, b ≠ a → c ≠ a → b ≠ c → ({a, b, c} : Finset (Fin n)) ∈ K) :
    starCompleteComplex a ≤ K := by
  classical
  intro S hS
  change S ∈ starCompleteComplex a at hS
  change S ∈ K
  rw [mem_starCompleteComplex_iff] at hS
  rcases hS with ⟨hSne, hcard⟩
  have huniv_card : (Finset.univ.erase a : Finset (Fin n)).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
  have hsub_tri : ∃ b c : Fin n, b ≠ a ∧ c ≠ a ∧ b ≠ c ∧ S ⊆ {a, b, c} := by
    rcases (by omega : (S.erase a).card = 0 ∨ (S.erase a).card = 1 ∨
        (S.erase a).card = 2) with h0 | h1 | h2
    · rcases Finset.exists_subset_card_eq (by omega : 2 ≤ (Finset.univ.erase a).card) with
        ⟨T, hTsub, hTcard⟩
      rcases Finset.card_eq_two.mp hTcard with ⟨b, c, hbc, rfl⟩
      have hba : b ≠ a := (Finset.mem_erase.mp (hTsub (by simp))).1
      have hca : c ≠ a := (Finset.mem_erase.mp (hTsub (by simp))).1
      refine ⟨b, c, hba, hca, hbc, fun i hi => ?_⟩
      by_cases hia : i = a
      · simp [hia]
      · exfalso
        have : i ∈ S.erase a := Finset.mem_erase.mpr ⟨hia, hi⟩
        rw [Finset.card_eq_zero.mp h0] at this
        exact Finset.notMem_empty i this
    · rcases Finset.card_eq_one.mp h1 with ⟨b, hb⟩
      have hb_mem : b ∈ S.erase a := by rw [hb]; simp
      have hba : b ≠ a := (Finset.mem_erase.mp hb_mem).1
      have hrem : 0 < ((Finset.univ.erase a).erase b).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩), huniv_card]
        omega
      rcases Finset.card_pos.mp hrem with ⟨c, hc⟩
      have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
      have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
      refine ⟨b, c, hba, hca, hcb.symm, fun i hi => ?_⟩
      by_cases hia : i = a
      · simp [hia]
      · have hib : i ∈ ({b} : Finset (Fin n)) := hb ▸ Finset.mem_erase.mpr ⟨hia, hi⟩
        simp [Finset.mem_singleton.mp hib]
    · rcases Finset.card_eq_two.mp h2 with ⟨b, c, hbc, hbc_eq⟩
      have hba : b ≠ a := (Finset.mem_erase.mp (by rw [hbc_eq]; simp)).1
      have hca : c ≠ a := (Finset.mem_erase.mp (by rw [hbc_eq]; simp)).1
      refine ⟨b, c, hba, hca, hbc, fun i hi => ?_⟩
      by_cases hia : i = a
      · simp [hia]
      · have hmem : i ∈ ({b, c} : Finset (Fin n)) := hbc_eq ▸ Finset.mem_erase.mpr ⟨hia, hi⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
        rcases hmem with rfl | rfl <;> simp
  rcases hsub_tri with ⟨b, c, hba, hca, hbc, hSsub⟩
  exact (K.isRelLowerSet_faces (htri b c hba hca hbc)).2 hSsub hSne

private theorem projLang_compl_uniqueOneLang {n : ℕ} (a : Fin n) :
    projLang ({a}ᶜ : Set (Fin n)) (uniqueOneLang n) =
      cardLeLang ({a}ᶜ : Set (Fin n)) 1 := by
  classical
  ext y
  rw [mem_projLang_iff, mem_cardLeLang_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_uniqueOneLang_iff] at hx
    let emb : ({a}ᶜ : Set (Fin n)) ↪ Fin n := Function.Embedding.subtype _
    have hsub : (Finset.univ.filter fun j : ({a}ᶜ : Set (Fin n)) => x j.1 = true).map emb ⊆
        Finset.univ.filter fun i : Fin n => x i = true := by
      intro i hi
      rcases Finset.mem_map.mp hi with ⟨j, hj, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj
    have hle := Finset.card_le_card hsub
    rw [Finset.card_map, hx] at hle
    exact hle
  · intro hy
    rcases (by omega : (Finset.univ.filter fun j : ({a}ᶜ : Set (Fin n)) => y j = true).card = 0 ∨
        (Finset.univ.filter fun j : ({a}ᶜ : Set (Fin n)) => y j = true).card = 1) with h0 | h1
    · refine ⟨unitWord n a, unitWord_mem_uniqueOneLang a, funext fun j => ?_⟩
      have hjne : j.1 ≠ a := j.2
      have hyj : y j = false := by
        cases h : y j with
        | false => rfl
        | true =>
          have : j ∈ Finset.univ.filter fun k : ({a}ᶜ : Set (Fin n)) => y k = true := by simp [h]
          rw [Finset.card_eq_zero.mp h0] at this
          exact absurd this (Finset.notMem_empty j)
      simp [unitWord, hjne, hyj]
    · rcases Finset.card_eq_one.mp h1 with ⟨j₀, hj₀⟩
      refine ⟨unitWord n j₀.1, unitWord_mem_uniqueOneLang j₀.1, funext fun j => ?_⟩
      have hmem : ∀ k : ({a}ᶜ : Set (Fin n)), y k = true ↔ k = j₀ := fun k => by
        have := Finset.ext_iff.mp hj₀ k
        simpa using this
      by_cases hjj₀ : j = j₀
      · subst hjj₀
        simp [unitWord, (hmem j).mpr rfl]
      · have hne : j.1 ≠ j₀.1 := fun h => hjj₀ (Subtype.ext h)
        cases hyj : y j with
        | false => simp [unitWord, hne]
        | true => exact absurd ((hmem j).mp hyj) hjj₀

/-- For `3 ≤ n` and every vertex `a : Fin n`, the star-complete complex `starCompleteComplex a`
is a minimal generating complex for `uniqueOneLang n`. -/
theorem minimalGen_starCompleteComplex_uniqueOneLang {n : ℕ} (hn : 3 ≤ n) (a : Fin n) :
    MinimalGen (starCompleteComplex a) (uniqueOneLang n) := by
  classical
  rw [minimalGen_iff]
  constructor
  · have hcard : 2 ≤ Fintype.card ({a}ᶜ : Set (Fin n)) := by
      have hcompl := Fintype.card_subtype_compl (fun i : Fin n => i = a)
      have h1 : Fintype.card {i : Fin n // i = a} = 1 := Fintype.card_unique
      have heq : Fintype.card ({a}ᶜ : Set (Fin n)) = Fintype.card {i : Fin n // ¬i = a} := rfl
      rw [heq]
      rw [h1, Fintype.card_fin] at hcompl
      omega
    have hgen_le : Generates (graphComplex (⊤ : SimpleGraph ({a}ᶜ : Set (Fin n))))
        (cardLeLang ({a}ᶜ : Set (Fin n)) 1) :=
      ((minimalGen_iff _ _).mp ((minimalGen_cardLeLang_one_iff hcard _).mpr rfl)).1
    rw [← projLang_compl_uniqueOneLang a] at hgen_le
    exact generates_coneJoin_of_projLang hgen_le
  · intro K hKgen hKle
    refine le_antisymm hKle (starCompleteComplex_le_of_triangles hn a fun b c hba hca hbc => ?_)
    rcases exists_triangle_mem_of_generates_uniqueOneLang hn hKgen b c hbc with
      ⟨d, hdb, hdc, hbcd⟩
    have hda : d = a := by
      by_contra hne
      have hmem : ({b, c, d} : Finset (Fin n)) ∈ starCompleteComplex a := hKle hbcd
      rw [mem_starCompleteComplex_iff] at hmem
      have ha_not : a ∉ ({b, c, d} : Finset (Fin n)) := by
        simp [hba.symm, hca.symm, Ne.symm hne]
      have herase : (({b, c, d} : Finset (Fin n)).erase a).card = 3 := by
        rw [Finset.erase_eq_of_notMem ha_not,
          Finset.card_insert_of_notMem (by simp [hbc, hdb.symm]), Finset.card_pair hdc.symm]
      omega
    rw [hda] at hbcd
    rwa [← triple_perm_bca a b c]

end StarCompleteFamily

section CharacterizationUpToFive

private theorem forces_false_or_of_inter_subset_dom {n : ℕ} {B J : Type} [Fintype J]
    {f : (J → B) → (Fin n → Bool)} (hf : GeneratesFun f (uniqueOneLang n))
    {α : J → Option B} {u v : Fin n} (huv : u ≠ v)
    (hdom : ∀ j : J, j ∈ inputWindow f u → j ∈ inputWindow f v → (α j).isSome) :
    Forces f α u false ∨ Forces f α v false := by
  classical
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hnu, hnv⟩
  rw [forces_iff] at hnu hnv
  push Not at hnu hnv
  rcases hnu with ⟨x, hxα, hxu⟩
  rcases hnv with ⟨y, hyα, hyv⟩
  have hxut : f x u = true := by cases h : f x u <;> simp_all
  have hyvt : f y v = true := by cases h : f y v <;> simp_all
  let z : J → B := fun j => if j ∈ inputWindow f u then x j else y j
  have hzu : f z u = true := by
    have hdet := (determines_iff f u _).mp (determines_inputWindow f u) z x fun j hj => by
      simp [z, Finset.mem_coe.mp hj]
    exact hdet.trans hxut
  have hzv : f z v = true := by
    have hdet := (determines_iff f v _).mp (determines_inputWindow f v) z y fun j hj => by
      dsimp only [z]
      split_ifs with hju
      · rcases Option.isSome_iff_exists.mp (hdom j hju (Finset.mem_coe.mp hj)) with ⟨val, hval⟩
        exact ((extends_iff x α).mp hxα j val hval).trans
          ((extends_iff y α).mp hyα j val hval).symm
      · rfl
    exact hdet.trans hyvt
  have hzL : f z ∈ uniqueOneLang n := by
    rw [generatesFun_iff] at hf
    exact hf ▸ Set.mem_range_self z
  exact huv (eq_of_true_of_mem_uniqueOneLang hzL hzu hzv)

private theorem lem_abc_ade_contradiction {B J : Type} [Fintype J] [DecidableEq J]
    {f : (J → B) → (Fin 5 → Bool)} (hf : GeneratesFun f (uniqueOneLang 5))
    {a b c d e : Fin 5}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (hno_abc : ∀ j : J, ¬(j ∈ inputWindow f a ∧ j ∈ inputWindow f b ∧ j ∈ inputWindow f c))
    (x₀ y x : J → B) (hya : f y a = true) (hxc : f x c = true)
    (hfc : Forces f (fun j => if j ∈ inputWindow f a then none else some (x₀ j)) c false)
    (hfe : Forces f (fun j => if j ∈ inputWindow f a then none else some (x₀ j)) e false)
    (hfd : Forces f (fun j => if j ∈ inputWindow f a then
      if j ∈ inputWindow f b ∧ j ∈ inputWindow f d then some (y j) else none
      else some (x₀ j)) d false) :
    False := by
  let z : J → B := fun j =>
    if j ∈ inputWindow f a then
      if j ∈ inputWindow f b then y j else x j
    else x₀ j
  have hz_alpha : Extends z (fun j => if j ∈ inputWindow f a then none else some (x₀ j)) := by
    rw [extends_iff]
    intro j val hval
    split_ifs at hval with hja
    cases hval
    simp [z, hja]
  have hz_beta : Extends z (fun j => if j ∈ inputWindow f a then
      if j ∈ inputWindow f b ∧ j ∈ inputWindow f d then some (y j) else none
      else some (x₀ j)) := by
    rw [extends_iff]
    intro j val hval
    split_ifs at hval with hja hbd_j
    · cases hval; simp [z, hja, hbd_j.1]
    · cases hval; simp [z, hja]
  have hzc : f z c = false := (forces_iff _ _ _ _).mp hfc z hz_alpha
  have hze : f z e = false := (forces_iff _ _ _ _).mp hfe z hz_alpha
  have hzd : f z d = false := (forces_iff _ _ _ _).mp hfd z hz_beta
  have hzb : f z b = false :=
    eq_false_of_agree_inter hf hab.symm hya fun j hja hjb => by simp [z, hja, hjb]
  have hza : f z a = false :=
    eq_false_of_agree_inter hf hac hxc fun j hjc hja => by
      have hjb : j ∉ inputWindow f b := fun hjb => hno_abc j ⟨hja, hjb, hjc⟩
      simp [z, hja, hjb]
  have hcard5 : ({a, b, c, d, e} : Finset (Fin 5)).card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had, hae]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd, hbe]),
      Finset.card_insert_of_notMem (by simp [hcd, hce]),
      Finset.card_pair hde]
  have huniv : ({a, b, c, d, e} : Finset (Fin 5)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa using hcard5)
  have hzf : f z = fun _ => false := by
    funext i
    have hi : i ∈ ({a, b, c, d, e} : Finset (Fin 5)) := huniv ▸ Finset.mem_univ i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hzL : f z ∈ uniqueOneLang 5 := by
    rw [generatesFun_iff] at hf
    exact hf ▸ Set.mem_range_self z
  rw [hzf] at hzL
  exact all_false_notMem_uniqueOneLang hzL

/-- If `K` generates `uniqueOneLang 5`, then for any pairwise distinct `a, b, c, d, e : Fin 5`,
`K` contains at least one of the two triangles `{a, b, c}` or `{a, d, e}`. -/
theorem exists_triangle_abc_or_ade {K : PreAbstractSimplicialComplex (Fin 5)}
    (hgen : Generates K (uniqueOneLang 5))
    {a b c d e : Fin 5}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    ({a, b, c} : Finset (Fin 5)) ∈ K ∨ ({a, d, e} : Finset (Fin 5)) ∈ K := by
  classical
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hno_abc_K, hno_ade_K⟩
  rw [generates_iff] at hgen
  rcases hgen with ⟨B, J, _, _, f, hf, hK⟩
  have hno_tri : ∀ {u v w : Fin 5}, ({u, v, w} : Finset (Fin 5)) ∉ K →
      ∀ j : J, ¬(j ∈ inputWindow f u ∧ j ∈ inputWindow f v ∧ j ∈ inputWindow f w) := by
    intro u v w hmem j ⟨hu, hv, hw⟩
    apply hmem
    apply hK
    change ({u, v, w} : Finset (Fin 5)) ∈ commComplex f
    rw [mem_commComplex_iff]
    refine ⟨by simp, j, (mem_jointInputWindow_iff f _ j).mpr fun i hi => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> assumption
  have hno_abc := hno_tri hno_abc_K
  have hno_ade := hno_tri hno_ade_K
  have hreach : ∀ i : Fin 5, ∃ x : J → B, f x i = true := fun i => by
    have hmem : unitWord 5 i ∈ Set.range f := by
      rw [generatesFun_iff] at hf
      exact hf.symm ▸ unitWord_mem_uniqueOneLang i
    rcases hmem with ⟨x, hx⟩
    exact ⟨x, by simp [hx, unitWord]⟩
  rcases hreach a with ⟨y, hya⟩
  let α : J → Option B := fun j => if j ∈ inputWindow f a then none else some (y j)
  have hbc_or : Forces f α b false ∨ Forces f α c false :=
    forces_false_or_of_inter_subset_dom hf hbc fun j hjb hjc => by
      have hja : j ∉ inputWindow f a := fun hja => hno_abc j ⟨hja, hjb, hjc⟩
      simp [α, hja]
  have hde_or : Forces f α d false ∨ Forces f α e false :=
    forces_false_or_of_inter_subset_dom hf hde fun j hjd hje => by
      have hja : j ∉ inputWindow f a := fun hja => hno_ade j ⟨hja, hjd, hje⟩
      simp [α, hja]
  have hstep : ∀ {b' c' d' e' : Fin 5},
      a ≠ b' → a ≠ c' → a ≠ d' → a ≠ e' →
      b' ≠ c' → b' ≠ d' → b' ≠ e' →
      c' ≠ d' → c' ≠ e' → d' ≠ e' →
      (∀ j : J, ¬(j ∈ inputWindow f a ∧ j ∈ inputWindow f b' ∧ j ∈ inputWindow f c')) →
      (∀ j : J, ¬(j ∈ inputWindow f a ∧ j ∈ inputWindow f d' ∧ j ∈ inputWindow f e')) →
      Forces f α c' false → Forces f α e' false → False := by
    intro b' c' d' e' hab' hac' had' hae' hbc' hbd' hbe' hcd' hce' hde'
      hno1 hno2 hfc' hfe'
    let β : J → Option B := fun j =>
      if j ∈ inputWindow f a then
        if j ∈ inputWindow f b' ∧ j ∈ inputWindow f d' then some (y j) else none
      else some (y j)
    have hbd_or : Forces f β b' false ∨ Forces f β d' false :=
      forces_false_or_of_inter_subset_dom hf hbd' fun j hjb hjd => by
        dsimp only [β]
        split_ifs with _ hbd_j
        · simp
        · exact absurd ⟨hjb, hjd⟩ hbd_j
        · simp
    rcases hbd_or with hfb' | hfd'
    · rcases hreach e' with ⟨xe, hxe⟩
      have hfb'' : Forces f (fun j => if j ∈ inputWindow f a then
          if j ∈ inputWindow f d' ∧ j ∈ inputWindow f b' then some (y j) else none
          else some (y j)) b' false := by
        have hβeq : (fun j => if j ∈ inputWindow f a then
            if j ∈ inputWindow f d' ∧ j ∈ inputWindow f b' then some (y j) else none
            else some (y j)) = β := by
          funext j; simp only [β, and_comm]
        rwa [hβeq]
      exact lem_abc_ade_contradiction hf had' hae' hab' hac' hde' hbd'.symm hcd'.symm
        hbe'.symm hce'.symm hbc' hno2 y y xe hya hxe hfe' hfc' hfb''
    · rcases hreach c' with ⟨xc, hxc⟩
      exact lem_abc_ade_contradiction hf hab' hac' had' hae' hbc' hbd' hbe'
        hcd' hce' hde' hno1 y y xc hya hxc hfc' hfe' hfd'
  rcases hbc_or with hfb | hfc <;> rcases hde_or with hfd | hfe
  · exact hstep hac hab hae had hbc.symm hce hcd hbe hbd hde.symm
      (fun j ⟨h1, h2, h3⟩ => hno_abc j ⟨h1, h3, h2⟩)
      (fun j ⟨h1, h2, h3⟩ => hno_ade j ⟨h1, h3, h2⟩) hfb hfd
  · exact hstep hac hab had hae hbc.symm hcd hce hbd hbe hde
      (fun j ⟨h1, h2, h3⟩ => hno_abc j ⟨h1, h3, h2⟩) hno_ade hfb hfe
  · exact hstep hab hac hae had hbc hbe hbd hce hcd hde.symm
      hno_abc (fun j ⟨h1, h2, h3⟩ => hno_ade j ⟨h1, h3, h2⟩) hfc hfd
  · exact hstep hab hac had hae hbc hbd hbe hcd hce hde hno_abc hno_ade hfc hfe

private theorem exists_starCompleteComplex_le_fin4 {K : PreAbstractSimplicialComplex (Fin 4)}
    (hgen : Generates K (uniqueOneLang 4)) :
    ∃ a : Fin 4, starCompleteComplex a ≤ K := by
  classical
  by_cases hall : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c → ({a, b, c} : Finset (Fin 4)) ∈ K
  · exact ⟨0, starCompleteComplex_le_of_triangles (by omega) 0 fun b c hba hca hbc =>
      hall 0 b c hba.symm hca.symm hbc⟩
  · push Not at hall
    rcases hall with ⟨a, b, c, hab, hac, hbc, hno⟩
    have htri_card : ({a, b, c} : Finset (Fin 4)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
    have hsdiff_card : (Finset.univ \ ({a, b, c} : Finset (Fin 4))).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, htri_card]
    rcases Finset.card_eq_one.mp hsdiff_card with ⟨d, hd⟩
    have hmem3 : ∀ s : Fin 4, s ≠ d → s ∈ ({a, b, c} : Finset (Fin 4)) := fun s hsd => by
      by_contra hsnot
      have hs : s ∈ ({d} : Finset (Fin 4)) :=
        hd ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hsnot⟩
      exact hsd (Finset.mem_singleton.mp hs)
    refine ⟨d, starCompleteComplex_le_of_triangles (by omega) d fun u v hud hvd huv => ?_⟩
    rcases exists_triangle_mem_of_generates_uniqueOneLang (by omega) hgen u v huv with
      ⟨w, hwu, hwv, huvw⟩
    have hwd : w = d := by
      by_contra hne
      have hsub : ({u, v, w} : Finset (Fin 4)) ⊆ {a, b, c} := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · exact hmem3 _ hud
        · exact hmem3 _ hvd
        · exact hmem3 _ hne
      have hcard_uvw : ({u, v, w} : Finset (Fin 4)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [huv, hwu.symm]), Finset.card_pair hwv.symm]
      have heq : ({u, v, w} : Finset (Fin 4)) = {a, b, c} :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      exact hno (heq ▸ huvw)
    rw [hwd] at huvw
    rwa [← triple_perm_bca d u v]

private theorem exists_starCompleteComplex_le_fin5 {K : PreAbstractSimplicialComplex (Fin 5)}
    (hgen : Generates K (uniqueOneLang 5)) :
    ∃ a : Fin 5, starCompleteComplex a ≤ K := by
  classical
  by_contra hnone
  push Not at hnone
  have hmiss : ∀ v : Fin 5, ∃ u w : Fin 5,
      u ≠ v ∧ w ≠ v ∧ u ≠ w ∧ ({v, u, w} : Finset (Fin 5)) ∉ K := fun v => by
    by_contra hall
    push Not at hall
    exact hnone v (starCompleteComplex_le_of_triangles (by omega) v fun u w huv hwv huw =>
      hall u w huv hwv huw)
  rcases hmiss 0 with ⟨b, c, hba, hca, hbc, hno_abc⟩
  let a : Fin 5 := 0
  have hab : a ≠ b := hba.symm
  have hac : a ≠ c := hca.symm
  have htri_card : ({a, b, c} : Finset (Fin 5)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  have hsdiff_card : (Finset.univ \ ({a, b, c} : Finset (Fin 5))).card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, htri_card]
  rcases Finset.card_eq_two.mp hsdiff_card with ⟨d, e, hde, hde_eq⟩
  have hd_not : d ∉ ({a, b, c} : Finset (Fin 5)) :=
    (Finset.mem_sdiff.mp (by rw [hde_eq]; simp)).2
  have he_not : e ∉ ({a, b, c} : Finset (Fin 5)) :=
    (Finset.mem_sdiff.mp (by rw [hde_eq]; simp)).2
  have had : a ≠ d := fun h => hd_not (by simp [h])
  have hbd : b ≠ d := fun h => hd_not (by simp [h])
  have hcd : c ≠ d := fun h => hd_not (by simp [h])
  have hae : a ≠ e := fun h => he_not (by simp [h])
  have hbe : b ≠ e := fun h => he_not (by simp [h])
  have hce : c ≠ e := fun h => he_not (by simp [h])
  have h_ade : ({a, d, e} : Finset (Fin 5)) ∈ K :=
    (exists_triangle_abc_or_ade hgen hab hac had hae hbc hbd hbe hcd hce hde).resolve_left hno_abc
  have h_bde : ({b, d, e} : Finset (Fin 5)) ∈ K :=
    (exists_triangle_abc_or_ade hgen hab.symm hbc hbd hbe hac had hae hcd hce hde).resolve_left
      (by rwa [triple_perm_bac])
  have h_cde : ({c, d, e} : Finset (Fin 5)) ∈ K :=
    (exists_triangle_abc_or_ade hgen hac.symm hbc.symm hcd hce hab had hae hbd hbe
      hde).resolve_left (by rwa [triple_perm_cab])
  have hde_all : ∀ w : Fin 5, w ≠ d → w ≠ e → ({w, d, e} : Finset (Fin 5)) ∈ K := by
    intro w hwd hwe
    have hw : w ∈ ({a, b, c} : Finset (Fin 5)) := by
      by_contra hwnot
      have hmem : w ∈ ({d, e} : Finset (Fin 5)) :=
        hde_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwnot⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact hwd rfl
      · exact hwe rfl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  rcases hmiss d with ⟨x, y, hxd, hyd, hxy, hno_dxy⟩
  have hxe : x ≠ e := fun h =>
    hno_dxy (by rw [h, triple_perm_bca y d e]; exact hde_all y hyd (h ▸ hxy.symm))
  have hye : y ≠ e := fun h =>
    hno_dxy (by rw [h, triple_perm_bac x d e]; exact hde_all x hxd (h ▸ hxy))
  have hxy_sub : ({x, y} : Finset (Fin 5)) ⊆ {a, b, c} := by
    intro t ht
    by_contra htnot
    have hmem : t ∈ ({d, e} : Finset (Fin 5)) :=
      hde_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, htnot⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht hmem
    rcases ht with rfl | rfl <;> rcases hmem with rfl | rfl
    · exact hxd rfl
    · exact hxe rfl
    · exact hyd rfl
    · exact hye rfl
  have hz_card : (({a, b, c} : Finset (Fin 5)) \ {x, y}).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hxy_sub, htri_card, Finset.card_pair hxy]
  rcases Finset.card_eq_one.mp hz_card with ⟨z, hz⟩
  have hz_mem : z ∈ ({a, b, c} : Finset (Fin 5)) :=
    (Finset.mem_sdiff.mp (by rw [hz]; simp)).1
  have hz_not : z ∉ ({x, y} : Finset (Fin 5)) :=
    (Finset.mem_sdiff.mp (by rw [hz]; simp)).2
  have hzx : z ≠ x := fun h => hz_not (by simp [h])
  have hzy : z ≠ y := fun h => hz_not (by simp [h])
  have hzd : z ≠ d := fun h => hd_not (h ▸ hz_mem)
  have hze : z ≠ e := fun h => he_not (h ▸ hz_mem)
  have hxyz_eq : ({x, y, z} : Finset (Fin 5)) = {a, b, c} := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact hxy_sub (by simp)
      · exact hxy_sub (by simp)
      · exact hz_mem
    · rw [htri_card, Finset.card_insert_of_notMem (by simp [hxy, hzx.symm]),
        Finset.card_pair hzy.symm]
  have hno_xyz : ({x, y, z} : Finset (Fin 5)) ∉ K := hxyz_eq.symm ▸ hno_abc
  have h_xze : ({x, z, e} : Finset (Fin 5)) ∈ K :=
    (exists_triangle_abc_or_ade hgen hxy hxd hzx.symm hxe hyd hzy.symm hye
      hzd.symm hde hze).resolve_left (by rwa [triple_perm_bca])
  have h_yze : ({y, z, e} : Finset (Fin 5)) ∈ K :=
    (exists_triangle_abc_or_ade hgen hxy.symm hyd hzy.symm hye hxd hzx.symm hxe
      hzd.symm hde hze).resolve_left (by rwa [triple_perm_cba])
  have h_dze : ({d, z, e} : Finset (Fin 5)) ∈ K :=
    (exists_triangle_abc_or_ade hgen hxd.symm hyd.symm hzd.symm hde hxy hzx.symm hxe
      hzy.symm hye hze).resolve_left hno_dxy
  have h5 : ({x, y, z, d, e} : Finset (Fin 5)) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_insert_of_notMem (by simp [hxy, hzx.symm, hxd, hxe]),
      Finset.card_insert_of_notMem (by simp [hzy.symm, hyd, hye]),
      Finset.card_insert_of_notMem (by simp [hzd, hze]),
      Finset.card_pair hde, Fintype.card_fin]
  have hze_all : ∀ w : Fin 5, w ≠ z → w ≠ e → ({w, z, e} : Finset (Fin 5)) ∈ K := by
    intro w hwz hwe
    have hw : w ∈ ({x, y, z, d, e} : Finset (Fin 5)) := h5 ▸ Finset.mem_univ w
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact h_xze
    · exact h_yze
    · exact absurd rfl hwz
    · exact h_dze
    · exact absurd rfl hwe
  rcases hmiss e with ⟨u, v, hue, hve, huv, hno_euv⟩
  have hud : u ≠ d := fun h =>
    hno_euv (by rw [h, triple_perm_cba v d e]; exact hde_all v (h ▸ huv.symm) hve)
  have hvd : v ≠ d := fun h =>
    hno_euv (by rw [h, triple_perm_cab u d e]; exact hde_all u (h ▸ huv) hue)
  have huz : u ≠ z := fun h =>
    hno_euv (by rw [h, triple_perm_cba v z e]; exact hze_all v (h ▸ huv.symm) hve)
  have hvz : v ≠ z := fun h =>
    hno_euv (by rw [h, triple_perm_cab u z e]; exact hze_all u (h ▸ huv) hue)
  have huv_sub : ({u, v} : Finset (Fin 5)) ⊆ {x, y} := by
    intro t ht
    have ht5 : t ∈ ({x, y, z, d, e} : Finset (Fin 5)) := h5 ▸ Finset.mem_univ t
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht ht5 ⊢
    rcases ht with rfl | rfl <;> rcases ht5 with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl huz
    · exact absurd rfl hud
    · exact absurd rfl hue
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl hvz
    · exact absurd rfl hvd
    · exact absurd rfl hve
  have huv_eq : ({u, v} : Finset (Fin 5)) = {x, y} :=
    Finset.eq_of_subset_of_card_le huv_sub (by rw [Finset.card_pair huv, Finset.card_pair hxy])
  have hno_xye : ({x, y, e} : Finset (Fin 5)) ∉ K := by
    have heq : ({x, y, e} : Finset (Fin 5)) = {e, u, v} := by
      have h1 : ({x, y, e} : Finset (Fin 5)) = insert e ({x, y} : Finset (Fin 5)) :=
        triple_perm_bca e x y
      rw [h1, ← huv_eq]
    rwa [heq]
  rcases exists_triangle_mem_of_generates_uniqueOneLang (by omega) hgen x y hxy with
    ⟨w, hwx, hwy, hxyw⟩
  have hw5 : w ∈ ({x, y, z, d, e} : Finset (Fin 5)) := h5 ▸ Finset.mem_univ w
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw5
  rcases hw5 with rfl | rfl | rfl | rfl | rfl
  · exact hwx rfl
  · exact hwy rfl
  · exact hno_xyz hxyw
  · exact hno_dxy (by rwa [triple_perm_bca w x y] at hxyw)
  · exact hno_xye hxyw

/-- For `3 ≤ n ≤ 5`, the minimal complexes generating `uniqueOneLang n` are precisely the
star-complete complexes `starCompleteComplex a`. -/
theorem minimalGen_uniqueOneLang_le_five_iff {n : ℕ} (hn3 : 3 ≤ n) (hn5 : n ≤ 5)
    (K : PreAbstractSimplicialComplex (Fin n)) :
    MinimalGen K (uniqueOneLang n) ↔ ∃ a : Fin n, K = starCompleteComplex a := by
  constructor
  · intro hmin
    rw [minimalGen_iff] at hmin
    rcases (by omega : n = 3 ∨ n = 4 ∨ n = 5) with rfl | rfl | rfl
    · have htop : K = ⊤ := (generates_uniqueOneLang_three_iff K).mp hmin.1
      refine ⟨0, ?_⟩
      rw [htop]
      refine SetLike.ext fun S => ?_
      rw [mem_preTop_uniqueOne_iff, mem_starCompleteComplex_iff]
      refine (and_iff_left ?_).symm
      have hsub : S.erase (0 : Fin 3) ⊆ Finset.univ.erase (0 : Fin 3) :=
        Finset.erase_subset_erase 0 (Finset.subset_univ S)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin] at hcard
      omega
    · rcases exists_starCompleteComplex_le_fin4 hmin.1 with ⟨a, ha⟩
      have hgen_a := ((minimalGen_iff _ _).mp
        (minimalGen_starCompleteComplex_uniqueOneLang (by omega) a)).1
      exact ⟨a, (hmin.2 _ hgen_a ha).symm⟩
    · rcases exists_starCompleteComplex_le_fin5 hmin.1 with ⟨a, ha⟩
      have hgen_a := ((minimalGen_iff _ _).mp
        (minimalGen_starCompleteComplex_uniqueOneLang (by omega) a)).1
      exact ⟨a, (hmin.2 _ hgen_a ha).symm⟩
  · rintro ⟨a, rfl⟩
    exact minimalGen_starCompleteComplex_uniqueOneLang hn3 a

end CharacterizationUpToFive

end Papers.arxiv_2511_21226
end
