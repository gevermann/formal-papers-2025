module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Dudek, Alan Frieze, Wesley Pegden,
   "Loose paths in random ordered hypergraphs", arXiv:2504.12196,
   https://arxiv.org/abs/2504.12196. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_12196.Defs
public import Papers.arxiv_2504_12196.Preliminaries

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.PNat.Defs
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Section 3 (Part 1): GREEDY and Wald's Inequality (`arXiv:2504.12196`)

Formalization of the greedy algorithm GREEDY and Wald's upper/lower bounds (Equation `(\ref{XK})`,
`LongOrderedPaths_rev_4_1_2026.tex`, `L537–551`) of Dudek–Frieze–Pegden (*Loose paths in random
ordered hypergraphs*, `arXiv:2504.12196`, rev. 2026-04-02).

## Main declarations

- `Papers.arxiv_2504_12196.greedyStepLenAt`, `greedyCountFrom`, `greedyCountFrom_def`:
  deterministic greedy step length at vertex `v : ℕ+` and greedy edge count within span `m`.
- `Papers.arxiv_2504_12196.greedyCountFrom_le_maxOrderedLoosePathLength`:
  pointwise domination `K ≤ ℓ_max` on restricted finite hypergraphs.
- `Papers.arxiv_2504_12196.wald_greedyCountFrom_lt`,
  `Papers.arxiv_2504_12196.wald_greedyCountFrom_le`,
  `Papers.arxiv_2504_12196.integral_greedyCountFrom_bounds`:
  Wald's strict lower bound `(n - 1) < (𝔼[K] + 1) * 𝔼[X]`, NBU upper bound
  `𝔼[K] * 𝔼[X] ≤ n - 1`, and Equation `(\ref{XK})`:
  `(n - 1) / 𝔼[X] - 1 ≤ 𝔼[K] ≤ (n - 1) / 𝔼[X]`.
- `Papers.arxiv_2504_12196.sub_one_div_expectedGreedyStep_le_integral_maxOrderedLoosePathLength`:
  expectation lower bound `(n - 1) / 𝔼[X] - 1 ≤ 𝔼[ℓ_max]`.

## Source correspondence

- Section 3 (`LongOrderedPaths_rev_4_1_2026.tex`, `L537–551`): GREEDY construction and Wald
  inequalities.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_12196

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped unitInterval

/-! ### GREEDY on `ℕ+` and Wald's inequalities -/

section GreedyWald

private lemma measurePreserving_comp_injective {α ι : Type*} (g : α → ι)
    (hg : Function.Injective g) (p : I) :
    MeasurePreserving (fun ω : ι → Bool ↦ ω ∘ g)
      (bernoulliHomMeasure ι p) (bernoulliHomMeasure α p) := by
  let S : Set ι := Set.range g
  let e : S ≃ α := (Equiv.ofInjective g hg).symm
  let φ₂ : (S → Bool) ≃ᵐ (α → Bool) := MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e
  have hcomp : (fun ω : ι → Bool ↦ ω ∘ g) = φ₂ ∘ S.domRestrict := by
    ext ω a; change ω (g a) = φ₂ (S.domRestrict ω) a
    have h1 := Equiv.piCongrLeft_apply_apply (fun _ ↦ Bool) e (S.domRestrict ω) (e.symm a)
    rw [Equiv.apply_symm_apply] at h1; exact h1.symm
  rw [hcomp]
  refine MeasurePreserving.comp (μb := bernoulliHomMeasure S p)
    ⟨φ₂.measurable, ?_⟩ ⟨Measurable.of_eval fun i ↦ measurable_pi_apply (i : ι), ?_⟩
  · rw [bernoulliHomMeasure_def, bernoulliHomMeasure_def]
    exact map_piCongrLeft_bernoulliProdMeasure (fun _ ↦ p) e
  · rw [bernoulliHomMeasure_def, bernoulliHomMeasure_def]
    exact map_domRestrict_bernoulliProdMeasure (fun _ ↦ p) S

private def pnatOfFin {n : ℕ} (i : Fin n) : ℕ+ := (i.1 + 1).toPNat (Nat.succ_pos i.1)

private lemma pnatOfFin_strictMono {n : ℕ} : StrictMono (pnatOfFin (n := n)) :=
  fun _ _ h ↦ (PNat.coe_lt_coe _ _).mp (Nat.succ_lt_succ h)

private lemma pnatOfFin_injective {n : ℕ} : Function.Injective (pnatOfFin (n := n)) :=
  pnatOfFin_strictMono.injective

private def finEdgeIndex {r n : ℕ} (e : EdgeIndex r (Fin n)) : EdgeIndex r ℕ+ :=
  ⟨e.1.map ⟨pnatOfFin, pnatOfFin_injective⟩, by simp [e.2]⟩

private lemma finEdgeIndex_injective {r n : ℕ} :
    Function.Injective (finEdgeIndex (r := r) (n := n)) := fun _ _ h ↦
  Subtype.ext (Finset.map_injective ⟨pnatOfFin, pnatOfFin_injective⟩ (congrArg Subtype.val h))

/-- Restrict an edge configuration on `ℕ+` to `Fin n` via `i ↦ i.1 + 1`. -/
def restrictFin {r : ℕ} (n : ℕ) (ω : EdgeConfig r ℕ+) : EdgeConfig r (Fin n) :=
  fun e ↦ ω (finEdgeIndex e)

private lemma measurePreserving_restrictFin {r : ℕ} (n : ℕ) (p : I) :
    MeasurePreserving (restrictFin (r := r) n)
      (hypergraphMeasure r ℕ+ p) (hypergraphMeasure r (Fin n) p) := by
  change MeasurePreserving (fun ω : EdgeConfig r ℕ+ ↦ ω ∘ finEdgeIndex) _ _
  rw [hypergraphMeasure_def, hypergraphMeasure_def]
  exact measurePreserving_comp_injective finEdgeIndex finEdgeIndex_injective p

private def shiftPNat (d : ℕ) (x : ℕ+) : ℕ+ := (x.1 + d).toPNat (Nat.add_pos_left x.2 d)

@[simp]
private lemma coe_shiftPNat (d : ℕ) (x : ℕ+) : ((shiftPNat d x : ℕ+) : ℕ) = (x : ℕ) + d := rfl

private lemma shiftPNat_injective (d : ℕ) : Function.Injective (shiftPNat d) :=
  fun _ _ h ↦ PNat.eq (Nat.add_right_cancel (congrArg PNat.val h))

private def shiftEdgeIndex {r : ℕ} (d : ℕ) (e : EdgeIndex r ℕ+) : EdgeIndex r ℕ+ :=
  ⟨e.1.map ⟨shiftPNat d, shiftPNat_injective d⟩, by simp [e.2]⟩

private lemma shiftEdgeIndex_injective {r : ℕ} (d : ℕ) :
    Function.Injective (shiftEdgeIndex (r := r) d) := fun _ _ h ↦
  Subtype.ext (Finset.map_injective ⟨shiftPNat d, shiftPNat_injective d⟩ (congrArg Subtype.val h))

private def shiftConfig {r : ℕ} (d : ℕ) (ω : EdgeConfig r ℕ+) : EdgeConfig r ℕ+ :=
  fun e ↦ ω (shiftEdgeIndex d e)

private lemma measurePreserving_shiftConfig {r : ℕ} (d : ℕ) (p : I) :
    MeasurePreserving (shiftConfig (r := r) d)
      (hypergraphMeasure r ℕ+ p) (hypergraphMeasure r ℕ+ p) := by
  change MeasurePreserving (fun ω : EdgeConfig r ℕ+ ↦ ω ∘ shiftEdgeIndex d) _ _
  rw [hypergraphMeasure_def]
  exact measurePreserving_comp_injective (shiftEdgeIndex d) (shiftEdgeIndex_injective d) p

private def hasEdgeFromLen (r : ℕ) (ω : EdgeConfig r ℕ+) (v : ℕ+) (s : ℕ) : Prop :=
  ∃ e : EdgeIndex r ℕ+, v ∈ e.1 ∧ (∀ u ∈ e.1, v ≤ u ∧ (u : ℕ) ≤ (v : ℕ) + s) ∧
    (∃ u ∈ e.1, (u : ℕ) = (v : ℕ) + s) ∧ ω e = true

private lemma hasEdgeFromLen_pos {r : ℕ} (hr : 2 ≤ r) {ω : EdgeConfig r ℕ+} {v : ℕ+} {s : ℕ}
    (h : hasEdgeFromLen r ω v s) : 0 < s := by
  rcases h with ⟨e, _, hbd, _, _⟩
  have hsub : e.1.image PNat.val ⊆ Finset.Icc (v : ℕ) ((v : ℕ) + s) := fun u hu ↦ by
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    exact Finset.mem_Icc.mpr ⟨(PNat.coe_le_coe _ _).mpr (hbd x hx).1, (hbd x hx).2⟩
  have hcard := (Finset.card_le_card hsub).trans_eq (Nat.card_Icc _ _)
  rw [Finset.card_image_of_injective _ PNat.coe_injective, e.2] at hcard; omega

/-- Deterministic length `i_r - v` of the shortest edge present in `ω` starting at `v : ℕ+`
(or `0` if no edge starting at `v` is present). -/
noncomputable def greedyStepLenAt (r : ℕ) (ω : EdgeConfig r ℕ+) (v : ℕ+) : ℕ := by
  classical exact if h : ∃ s : ℕ, hasEdgeFromLen r ω v s then Nat.find h else 0

private lemma greedyStepLenAt_eq_iff (r : ℕ) (ω : EdgeConfig r ℕ+) (v : ℕ+) {k : ℕ}
    (hk : 0 < k) :
    greedyStepLenAt r ω v = k ↔
      hasEdgeFromLen r ω v k ∧ ∀ s < k, ¬ hasEdgeFromLen r ω v s := by
  classical
  rw [greedyStepLenAt]; split_ifs with hex
  · exact Nat.find_eq_iff hex
  · exact ⟨fun h ↦ absurd h.symm hk.ne', fun ⟨h, _⟩ ↦ absurd ⟨k, h⟩ hex⟩

private lemma greedyStepLenAt_eq_zero_iff {r : ℕ} (hr : 2 ≤ r) (ω : EdgeConfig r ℕ+) (v : ℕ+) :
    greedyStepLenAt r ω v = 0 ↔ ¬ ∃ s, hasEdgeFromLen r ω v s := by
  classical
  rw [greedyStepLenAt]; split_ifs with hex
  · exact ⟨fun h ↦ absurd h (hasEdgeFromLen_pos hr (Nat.find_spec hex)).ne', fun h ↦ absurd hex h⟩
  · exact ⟨fun _ ↦ hex, fun _ ↦ rfl⟩

private lemma greedyStepLenAt_pos_spec {r : ℕ} {ω : EdgeConfig r ℕ+} {v : ℕ+}
    (h : 0 < greedyStepLenAt r ω v) :
    hasEdgeFromLen r ω v (greedyStepLenAt r ω v) ∧
      ∀ s < greedyStepLenAt r ω v, ¬ hasEdgeFromLen r ω v s :=
  (greedyStepLenAt_eq_iff r ω v h).mp rfl

/-- Number of edges chosen by GREEDY starting at `v : ℕ+` within remaining span budget `m`. -/
noncomputable def greedyCountFrom (r : ℕ) (ω : EdgeConfig r ℕ+) (v : ℕ+) (m : ℕ) : ℕ :=
  let s := greedyStepLenAt r ω v
  if h : 0 < s ∧ s ≤ m then 1 + greedyCountFrom r ω (v + s.toPNat h.1) (m - s) else 0
termination_by m
decreasing_by omega

/-- Definitional unfolding of `greedyCountFrom`. -/
lemma greedyCountFrom_def (r : ℕ) (ω : EdgeConfig r ℕ+) (v : ℕ+) (m : ℕ) :
    greedyCountFrom r ω v m =
      if h : 0 < greedyStepLenAt r ω v ∧ greedyStepLenAt r ω v ≤ m then
        1 + greedyCountFrom r ω (v + (greedyStepLenAt r ω v).toPNat h.1)
          (m - greedyStepLenAt r ω v)
      else 0 := by rw [greedyCountFrom]

private lemma greedyCountFrom_le (r : ℕ) (ω : EdgeConfig r ℕ+) (m : ℕ) (v : ℕ+) :
    greedyCountFrom r ω v m ≤ m := by
  induction m using Nat.strong_induction_on generalizing v with
  | ind m ih =>
    rw [greedyCountFrom_def]; split_ifs with h
    · have := ih (m - greedyStepLenAt r ω v) (by omega) (v + (greedyStepLenAt r ω v).toPNat h.1)
      omega
    · exact Nat.zero_le m

private lemma hasEdgeFromLen_shift {r : ℕ} (ω : EdgeConfig r ℕ+) (d : ℕ) (v : ℕ+) (s : ℕ) :
    hasEdgeFromLen r ω (shiftPNat d v) s ↔ hasEdgeFromLen r (shiftConfig d ω) v s := by
  refine ⟨?_, ?_⟩
  · rintro ⟨e, hv, hbd, ⟨u, hu, hueq⟩, hωe⟩
    have hv_gt : ∀ x ∈ e.1, d < (x : ℕ) := fun x hx ↦ by
      have h1 := (PNat.coe_le_coe _ _).mpr (hbd x hx).1
      have hv0 : 0 < (v : ℕ) := v.2; rw [coe_shiftPNat] at h1; omega
    let unshift : ℕ+ → ℕ+ := fun x ↦
      if h : d < (x : ℕ) then ((x : ℕ) - d).toPNat (Nat.sub_pos_of_lt h) else 1
    have hun : ∀ x ∈ e.1, shiftPNat d (unshift x) = x := fun x hx ↦ by
      have hdx : d < (x : ℕ) := hv_gt x hx
      refine PNat.eq ?_
      simp only [unshift, dite_eq_left hdx, coe_shiftPNat]
      change (x : ℕ) - d + d = (x : ℕ)
      omega
    let e' : Finset ℕ+ := e.1.image unshift
    have hinj : Set.InjOn unshift e.1 := fun x hx y hy hxy ↦ by
      rw [← hun x hx, ← hun y hy, hxy]
    have hmap : e'.map ⟨shiftPNat d, shiftPNat_injective d⟩ = e.1 := by
      ext y; simp only [Finset.mem_map, Finset.mem_image, e', Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hy⟩ ↦ hy ▸ (hun x hx).symm ▸ hx,
        fun hy ↦ ⟨unshift y, ⟨y, hy, rfl⟩, hun y hy⟩⟩
    have he'_card : #e' = r := by rw [Finset.card_image_of_injOn hinj, e.2]
    refine ⟨⟨e', he'_card⟩, Finset.mem_image.mpr ⟨_, hv, shiftPNat_injective d (hun _ hv)⟩,
      fun y hy ↦ ?_, ⟨unshift u, Finset.mem_image.mpr ⟨u, hu, rfl⟩, ?_⟩, ?_⟩
    · rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      have hxu := congrArg PNat.val (hun x hx)
      have h1 := (PNat.coe_le_coe _ _).mpr (hbd x hx).1; have h2 := (hbd x hx).2
      rw [coe_shiftPNat] at hxu h1 h2
      exact ⟨(PNat.coe_le_coe _ _).mp (by omega), by omega⟩
    · have huu := congrArg PNat.val (hun u hu)
      rw [coe_shiftPNat] at huu
      rw [coe_shiftPNat] at hueq
      omega
    · change ω (shiftEdgeIndex d ⟨e', he'_card⟩) = true
      rwa [show shiftEdgeIndex d ⟨e', he'_card⟩ = e from Subtype.ext hmap]
  · rintro ⟨e, hv, hbd, ⟨u, hu, hueq⟩, hωe⟩
    refine ⟨shiftEdgeIndex d e, Finset.mem_map.mpr ⟨v, hv, rfl⟩, fun x hx ↦ ?_,
      ⟨shiftPNat d u, Finset.mem_map.mpr ⟨u, hu, rfl⟩, by simp only [coe_shiftPNat]; omega⟩, hωe⟩
    rcases Finset.mem_map.mp hx with ⟨y, hy, hyx⟩
    change shiftPNat d y = x at hyx; subst hyx
    have hy1 := (PNat.coe_le_coe _ _).mpr (hbd y hy).1; have hy2 := (hbd y hy).2
    exact ⟨(PNat.coe_le_coe _ _).mp (by simp only [coe_shiftPNat]; omega),
      by simp only [coe_shiftPNat]; omega⟩

private lemma greedyStepLenAt_shift {r : ℕ} (hr : 2 ≤ r) (ω : EdgeConfig r ℕ+) (d : ℕ)
    (v : ℕ+) :
    greedyStepLenAt r ω (shiftPNat d v) = greedyStepLenAt r (shiftConfig d ω) v := by
  by_cases h : greedyStepLenAt r (shiftConfig d ω) v = 0
  · rw [h, greedyStepLenAt_eq_zero_iff hr]
    simpa only [hasEdgeFromLen_shift] using (greedyStepLenAt_eq_zero_iff hr _ _).mp h
  · have hpos : 0 < greedyStepLenAt r (shiftConfig d ω) v := Nat.pos_of_ne_zero h
    obtain ⟨h1, h2⟩ := greedyStepLenAt_pos_spec hpos
    exact (greedyStepLenAt_eq_iff r _ _ hpos).mpr
      ⟨(hasEdgeFromLen_shift ω d v _).mpr h1,
       fun s hs ↦ mt (hasEdgeFromLen_shift ω d v s).mp (h2 s hs)⟩

private lemma greedyCountFrom_shift {r : ℕ} (hr : 2 ≤ r) (ω : EdgeConfig r ℕ+) (d : ℕ)
    (m : ℕ) (v : ℕ+) :
    greedyCountFrom r ω (shiftPNat d v) m = greedyCountFrom r (shiftConfig d ω) v m := by
  induction m using Nat.strong_induction_on generalizing v with
  | ind m ih =>
    rw [greedyCountFrom_def, greedyCountFrom_def, greedyStepLenAt_shift hr]
    split_ifs with h
    · have hadd : shiftPNat d v + (greedyStepLenAt r (shiftConfig d ω) v).toPNat h.1 =
          shiftPNat d (v + (greedyStepLenAt r (shiftConfig d ω) v).toPNat h.1) :=
        PNat.eq (Nat.add_right_comm v.1 d _)
      rw [hadd, ih (m - greedyStepLenAt r (shiftConfig d ω) v) (by omega)]
    · rfl

private noncomputable def greedyPathList (r : ℕ) (ω : EdgeConfig r ℕ+) (v : ℕ+) (m : ℕ) :
    List (Finset ℕ+) :=
  let s := greedyStepLenAt r ω v
  if h : 0 < s ∧ s ≤ m then
    (Classical.choose (greedyStepLenAt_pos_spec h.1).1).1 ::
      greedyPathList r ω (v + s.toPNat h.1) (m - s)
  else []
termination_by m
decreasing_by omega

private lemma greedyPathList_spec {r : ℕ} (ω : EdgeConfig r ℕ+) (m : ℕ) (v : ℕ+) :
    (greedyPathList r ω v m).length = greedyCountFrom r ω v m ∧
      (∀ e ∈ greedyPathList r ω v m, ∃ he : #e = r, ω ⟨e, he⟩ = true) ∧
      (∀ e ∈ greedyPathList r ω v m, ∀ u ∈ e, v ≤ u ∧ (u : ℕ) ≤ (v : ℕ) + m) ∧
      (greedyPathList r ω v m).IsChain
        (fun e₁ e₂ ↦ ∃ (h₁ : e₁.Nonempty) (h₂ : e₂.Nonempty), e₁.max' h₁ = e₂.min' h₂) ∧
      ∀ e₀, (greedyPathList r ω v m).head? = some e₀ → ∃ hne : e₀.Nonempty, e₀.min' hne = v := by
  induction m using Nat.strong_induction_on generalizing v with
  | ind m ih =>
    rw [greedyPathList, greedyCountFrom_def]; split_ifs with h
    · set s := greedyStepLenAt r ω v; let v' : ℕ+ := v + s.toPNat h.1
      set e := Classical.choose (greedyStepLenAt_pos_spec h.1).1
      obtain ⟨hv, hbd, ⟨umax, humax_mem, humax_eq⟩, hωe⟩ :=
        Classical.choose_spec (greedyStepLenAt_pos_spec h.1).1
      have hne_e : e.1.Nonempty := ⟨v, hv⟩
      have hmin_e : e.1.min' hne_e = v :=
        (Finset.min'_eq_iff _ _ _).mpr ⟨hv, fun u hu ↦ (hbd u hu).1⟩
      have hv'_coe : (v' : ℕ) = (v : ℕ) + s := rfl
      have hmax_e : e.1.max' hne_e = v' := (Finset.max'_eq_iff _ _ _).mpr
        ⟨(PNat.eq (hv'_coe ▸ humax_eq) : umax = v') ▸ humax_mem,
          fun u hu ↦ (PNat.coe_le_coe _ _).mp (hv'_coe ▸ (hbd u hu).2)⟩
      obtain ⟨ih_len, ih_mem, ih_bd, ih_chain, ih_head⟩ := ih (m - s) (by omega) v'
      refine ⟨by rw [List.length_cons, ih_len, add_comm],
        fun x hx ↦ (List.mem_cons.mp hx).elim (fun h1 ↦ h1 ▸ ⟨e.2, hωe⟩) (ih_mem x),
        fun x hx u hu ↦ ?_, ?_, fun e₀ hh ↦ by
          simp only [List.head?_cons, Option.some.injEq] at hh; exact hh ▸ ⟨hne_e, hmin_e⟩⟩
      · rcases List.mem_cons.mp hx with rfl | h2
        · exact ⟨(hbd u hu).1, (hbd u hu).2.trans (by omega)⟩
        · obtain ⟨hb1, hb2⟩ := ih_bd x h2 u hu
          exact ⟨((PNat.coe_le_coe _ _).mp (by rw [hv'_coe]; omega)).trans hb1,
            hb2.trans (by rw [hv'_coe]; omega)⟩
      · cases htail : greedyPathList r ω v' (m - s) with
        | nil => exact List.isChain_singleton _
        | cons e₂ _ =>
          rw [List.isChain_cons_cons]
          obtain ⟨hne₂, hmin₂⟩ := ih_head e₂ (by rw [htail]; rfl)
          exact ⟨⟨hne_e, hne₂, hmax_e.trans hmin₂.symm⟩, htail ▸ ih_chain⟩
    · exact ⟨rfl, fun _ hx ↦ by simp at hx, fun _ hx ↦ by simp at hx,
        List.IsChain.nil, fun _ hh ↦ by simp at hh⟩

private def finEdgeOfPNat (n : ℕ) (e : Finset ℕ+) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ pnatOfFin i ∈ e)

private lemma map_finEdgeOfPNat {n : ℕ} {e : Finset ℕ+} (he : ∀ u ∈ e, (u : ℕ) ≤ n) :
    (finEdgeOfPNat n e).map ⟨pnatOfFin, pnatOfFin_injective⟩ = e := by
  ext u; simp only [Finset.mem_map, finEdgeOfPNat, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  refine ⟨fun ⟨_, hi, h⟩ ↦ h ▸ hi, fun hu ↦ ?_⟩
  have hun : (u : ℕ) ≤ n := he u hu; have hu_pos : 0 < (u : ℕ) := u.2
  let i : Fin n := ⟨(u : ℕ) - 1, by omega⟩
  have hpe : pnatOfFin i = u := PNat.eq (by change (u : ℕ) - 1 + 1 = (u : ℕ); omega)
  exact ⟨i, hpe.symm ▸ hu, hpe⟩

private lemma map_min'_max' {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α ↪ β} (hf : StrictMono f) {s : Finset α} (hs : s.Nonempty) :
    (s.map f).min' hs.map = f (s.min' hs) ∧
      (s.map f).max' hs.map = f (s.max' hs) := by
  refine ⟨(Finset.min'_eq_iff _ _ _).mpr ⟨Finset.mem_map.mpr ⟨_, Finset.min'_mem s hs, rfl⟩,
    fun b hb ↦ ?_⟩, (Finset.max'_eq_iff _ _ _).mpr ⟨Finset.mem_map.mpr
    ⟨_, Finset.max'_mem s hs, rfl⟩, fun b hb ↦ ?_⟩⟩
  · rcases Finset.mem_map.mp hb with ⟨a, ha, rfl⟩; exact hf.monotone (Finset.min'_le s a ha)
  · rcases Finset.mem_map.mp hb with ⟨a, ha, rfl⟩; exact hf.monotone (Finset.le_max' s a ha)

/-- GREEDY on `ℕ+` up to vertex `n` (`span = n - 1`) yields a valid ordered loose path of length
`greedyCountFrom r ω 1 (n - 1)` in the restricted hypergraph on `Fin n` (`L551`: `Y ≥ K`). -/
theorem greedyCountFrom_le_maxOrderedLoosePathLength {r n : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n)
    (ω : EdgeConfig r ℕ+) :
    greedyCountFrom r ω 1 (n - 1) ≤
      maxOrderedLoosePathLength (fromEdgeConfig (restrictFin n ω)) := by
  set es := greedyPathList r ω 1 (n - 1)
  obtain ⟨hlen, hmem, hbd, hchain, _⟩ := greedyPathList_spec ω (n - 1) 1
  let H := fromEdgeConfig (restrictFin n ω); let es' := es.map (finEdgeOfPNat n)
  have mk_ne : ∀ {e : Finset ℕ+}, e.Nonempty → (∀ u ∈ e, (u : ℕ) ≤ n) →
      (finEdgeOfPNat n e).Nonempty := fun ⟨u, hu⟩ hle ↦ by
    have hu_pos : 0 < (u : ℕ) := u.2; have hu_n := hle u hu
    let j : Fin n := ⟨(u : ℕ) - 1, by omega⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (PNat.eq (by change (u : ℕ) - 1 + 1 = (u : ℕ); omega) : pnatOfFin j = u).symm ▸ hu⟩⟩
  have hes' : IsOrderedLoosePath H es' := (isOrderedLoosePath_iff H es').mpr ⟨fun f hf ↦ by
    rcases List.mem_map.mp hf with ⟨e, he, rfl⟩; obtain ⟨her, hωe⟩ := hmem e he
    have hbd_n : ∀ u ∈ e, (u : ℕ) ≤ n := fun u hu ↦ by
      have := (hbd e he u hu).2; change (u : ℕ) ≤ 1 + (n - 1) at this; omega
    have hmap := map_finEdgeOfPNat hbd_n
    have hfcard : #(finEdgeOfPNat n e) = r := by
      simpa [Finset.card_map, her] using congrArg Finset.card hmap
    refine (mem_edges_fromEdgeConfig_of_card hfcard).mpr ?_
    change ω (finEdgeIndex ⟨finEdgeOfPNat n e, hfcard⟩) = true
    rwa [show finEdgeIndex ⟨finEdgeOfPNat n e, hfcard⟩ = ⟨e, her⟩ from Subtype.ext hmap], by
    rw [List.isChain_iff_getElem] at hchain ⊢
    intro i hi; dsimp only [es'] at hi ⊢; rw [List.length_map] at hi; simp only [List.getElem_map]
    obtain ⟨h₁, h₂, hlink⟩ := hchain i hi
    have hbd₁ : ∀ u ∈ es[i], (u : ℕ) ≤ n := fun u hu ↦ by
      have := (hbd es[i] (List.getElem_mem _) u hu).2; dsimp at this; omega
    have hbd₂ : ∀ u ∈ es[i + 1], (u : ℕ) ≤ n := fun u hu ↦ by
      have := (hbd es[i + 1] (List.getElem_mem hi) u hu).2; dsimp at this; omega
    have hf₁ := mk_ne h₁ hbd₁; have hf₂ := mk_ne h₂ hbd₂
    have hmax1 : pnatOfFin ((finEdgeOfPNat n es[i]).max' hf₁) = es[i].max' h₁ := by
      have h :=
        (map_min'_max' (f := ⟨pnatOfFin, pnatOfFin_injective⟩) pnatOfFin_strictMono hf₁).2
      have hm := map_finEdgeOfPNat hbd₁
      dsimp only [es] at hm ⊢
      simpa only [Function.Embedding.coeFn_mk, hm] using h.symm
    have hmin2 : pnatOfFin ((finEdgeOfPNat n es[i + 1]).min' hf₂) = es[i + 1].min' h₂ := by
      have h :=
        (map_min'_max' (f := ⟨pnatOfFin, pnatOfFin_injective⟩) pnatOfFin_strictMono hf₂).1
      have hm := map_finEdgeOfPNat hbd₂
      dsimp only [es] at hm ⊢
      simpa only [Function.Embedding.coeFn_mk, hm] using h.symm
    exact ⟨hf₁, hf₂, pnatOfFin_injective (by rw [hmax1, hmin2, hlink])⟩⟩
  refine (le_maxOrderedLoosePathLength_iff hr).mpr ⟨es', hes', ?_⟩
  dsimp only [es']
  rw [List.length_map, hlen]

private noncomputable def edgesFromOneLe (r M : ℕ) : Finset (EdgeIndex r ℕ+) := by
  classical
  exact ((Finset.univ : Finset (EdgeIndex r (Fin M))).filter
    (fun e ↦ ∃ i ∈ e.1, i.1 = 0)).map ⟨finEdgeIndex, finEdgeIndex_injective⟩

private lemma mem_edgesFromOneLe_iff {r M : ℕ} (hM : 1 ≤ M) {e : EdgeIndex r ℕ+} :
    e ∈ edgesFromOneLe r M ↔ (1 : ℕ+) ∈ e.1 ∧ ∀ v ∈ e.1, (v : ℕ) ≤ M := by
  classical
  rw [edgesFromOneLe, Finset.mem_map]; refine ⟨?_, fun ⟨h1, hbd⟩ ↦ ?_⟩
  · rintro ⟨f, hf, rfl⟩; obtain ⟨i, hi, hi0⟩ := (Finset.mem_filter.mp hf).2
    refine ⟨Finset.mem_map.mpr ⟨i, hi, PNat.eq (by change i.1 + 1 = 1; omega)⟩, fun v hv ↦ ?_⟩
    rcases Finset.mem_map.mp hv with ⟨j, _, rfl⟩; change j.1 + 1 ≤ M; omega
  · have hmap := map_finEdgeOfPNat hbd
    have hcard : #(finEdgeOfPNat M e.1) = r := by
      simpa [Finset.card_map, e.2] using congrArg Finset.card hmap
    let i₀ : Fin M := ⟨0, hM⟩
    refine ⟨⟨finEdgeOfPNat M e.1, hcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (PNat.eq rfl : pnatOfFin i₀ = 1).symm ▸ h1⟩,
        rfl⟩⟩, Subtype.ext hmap⟩

private lemma card_edgesFromOneLe {r M : ℕ} (hr : 1 ≤ r) (hM : 1 ≤ M) :
    #(edgesFromOneLe r M) = (M - 1).choose (r - 1) := by
  classical
  let i₀ : Fin M := ⟨0, hM⟩
  rw [edgesFromOneLe, Finset.card_map,
    show (M - 1).choose (r - 1) =
        #(((Finset.univ : Finset (Fin M)).erase i₀).powersetCard (r - 1))
      by simp [Finset.card_powersetCard, Finset.card_erase_of_mem]]
  refine Finset.card_bij (fun e _ ↦ e.1.erase i₀) (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ heq ↦ ?_)
    (fun s hs ↦ ?_)
  · obtain ⟨i, hi, hi0⟩ := (Finset.mem_filter.mp he).2
    refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase i₀ (Finset.subset_univ _), ?_⟩
    rw [Finset.card_erase_of_mem ((Fin.ext hi0 : i = i₀) ▸ hi), e.2]
  · obtain ⟨i₁, hi₁, h10⟩ := (Finset.mem_filter.mp he₁).2
    obtain ⟨i₂, hi₂, h20⟩ := (Finset.mem_filter.mp he₂).2
    have h1 : e₁.1 = insert i₀ (e₁.1.erase i₀) :=
      (Finset.insert_erase ((Fin.ext h10 : i₁ = i₀) ▸ hi₁)).symm
    have h2 : e₂.1 = insert i₀ (e₂.1.erase i₀) :=
      (Finset.insert_erase ((Fin.ext h20 : i₂ = i₀) ▸ hi₂)).symm
    exact Subtype.ext (h1.trans (congrArg (insert i₀) heq) |>.trans h2.symm)
  · rcases Finset.mem_powersetCard.mp hs with ⟨hs_sub, hs_card⟩
    have hi₀_not : i₀ ∉ s := fun h ↦ (Finset.mem_erase.mp (hs_sub h)).1 rfl
    have he_card : #(insert i₀ s) = r := by
      rw [Finset.card_insert_of_notMem hi₀_not, hs_card]; omega
    exact ⟨⟨insert i₀ s, he_card⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ⟨i₀, Finset.mem_insert_self _ _, rfl⟩⟩, Finset.erase_insert hi₀_not⟩

private noncomputable def edgesFromOneEq (r M : ℕ) : Finset (EdgeIndex r ℕ+) := by
  classical
  exact if hM : 2 ≤ M then
    ((Finset.univ : Finset (EdgeIndex r (Fin M))).filter
      (fun e ↦ ⟨0, by omega⟩ ∈ e.1 ∧ ⟨M - 1, by omega⟩ ∈ e.1)).map
      ⟨finEdgeIndex, finEdgeIndex_injective⟩
  else ∅

private lemma mem_edgesFromOneEq_iff {r M : ℕ} (hM : 2 ≤ M) {e : EdgeIndex r ℕ+} :
    e ∈ edgesFromOneEq r M ↔
      (1 : ℕ+) ∈ e.1 ∧ (∀ v ∈ e.1, (v : ℕ) ≤ M) ∧ ∃ v ∈ e.1, (v : ℕ) = M := by
  classical
  rw [edgesFromOneEq, dite_eq_left hM, Finset.mem_map]
  refine ⟨?_, fun ⟨h1, hbd, ⟨v, hv, hvM⟩⟩ ↦ ?_⟩
  · rintro ⟨f, hf, rfl⟩; obtain ⟨h0, hM1⟩ := (Finset.mem_filter.mp hf).2
    refine ⟨Finset.mem_map.mpr ⟨_, h0, PNat.eq rfl⟩, fun v hv ↦ ?_,
      ⟨pnatOfFin ⟨M - 1, by omega⟩, Finset.mem_map.mpr ⟨_, hM1, rfl⟩,
        by change M - 1 + 1 = M; omega⟩⟩
    rcases Finset.mem_map.mp hv with ⟨j, _, rfl⟩; change j.1 + 1 ≤ M; omega
  · have hmap := map_finEdgeOfPNat hbd
    have hcard : #(finEdgeOfPNat M e.1) = r := by
      simpa [Finset.card_map, e.2] using congrArg Finset.card hmap
    let i₀ : Fin M := ⟨0, by omega⟩; let i₁ : Fin M := ⟨M - 1, by omega⟩
    refine ⟨⟨finEdgeOfPNat M e.1, hcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (PNat.eq rfl : pnatOfFin i₀ = 1).symm ▸ h1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (PNat.eq (by change M - 1 + 1 = (v : ℕ); omega) : pnatOfFin i₁ = v).symm ▸ hv⟩⟩,
      Subtype.ext hmap⟩

private lemma card_edgesFromOneEq {r M : ℕ} (hr : 2 ≤ r) (hM : 2 ≤ M) :
    #(edgesFromOneEq r M) = (M - 2).choose (r - 2) := by
  classical
  let i₀ : Fin M := ⟨0, by omega⟩; let i₁ : Fin M := ⟨M - 1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
  have hi₁M : i₁ ∈ (Finset.univ : Finset (Fin M)).erase i₀ :=
    Finset.mem_erase.mpr ⟨hi₀₁.symm, Finset.mem_univ _⟩
  rw [edgesFromOneEq, dite_eq_left hM, Finset.card_map,
    show (M - 2).choose (r - 2) =
        #((((Finset.univ : Finset (Fin M)).erase i₀).erase i₁).powersetCard (r - 2)) by
      simp [Finset.card_powersetCard, Finset.card_erase_of_mem hi₁M,
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Nat.sub_sub]]
  refine Finset.card_bij (fun e _ ↦ (e.1.erase i₀).erase i₁)
    (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ heq ↦ ?_) (fun s hs ↦ ?_)
  · obtain ⟨hi0, hi1⟩ := (Finset.mem_filter.mp he).2
    refine Finset.mem_powersetCard.mpr
      ⟨Finset.erase_subset_erase i₁ (Finset.erase_subset_erase i₀ (Finset.subset_univ _)), ?_⟩
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi₀₁.symm, hi1⟩),
      Finset.card_erase_of_mem hi0, e.2, Nat.sub_sub]
  · obtain ⟨h10, h11⟩ := (Finset.mem_filter.mp he₁).2
    obtain ⟨h20, h21⟩ := (Finset.mem_filter.mp he₂).2
    have h1 : e₁.1 = insert i₀ (insert i₁ ((e₁.1.erase i₀).erase i₁)) := by
      rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hi₀₁.symm, h11⟩), Finset.insert_erase h10]
    have h2 : e₂.1 = insert i₀ (insert i₁ ((e₂.1.erase i₀).erase i₁)) := by
      rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hi₀₁.symm, h21⟩), Finset.insert_erase h20]
    exact Subtype.ext (h1.trans (congrArg (insert i₀ ∘ insert i₁) heq) |>.trans h2.symm)
  · rcases Finset.mem_powersetCard.mp hs with ⟨hs_sub, hs_card⟩
    have hi₁_not : i₁ ∉ s := fun h ↦ (Finset.mem_erase.mp (hs_sub h)).1 rfl
    have hi₀_not : i₀ ∉ insert i₁ s := by
      rw [Finset.mem_insert, not_or]
      exact ⟨hi₀₁, fun h ↦ (Finset.mem_erase.mp (Finset.erase_subset _ _ (hs_sub h))).1 rfl⟩
    have he_card : #(insert i₀ (insert i₁ s)) = r := by
      rw [Finset.card_insert_of_notMem hi₀_not, Finset.card_insert_of_notMem hi₁_not, hs_card]
      omega
    exact ⟨⟨insert i₀ (insert i₁ s), he_card⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.mem_insert_self _ _,
        Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩,
      by rw [Finset.erase_insert hi₀_not, Finset.erase_insert hi₁_not]⟩

private lemma hypergraphMeasure_real_forall_false_pnat {r : ℕ} (p : I)
    (S : Finset (EdgeIndex r ℕ+)) :
    (hypergraphMeasure r ℕ+ p).real (⋂ e ∈ S, (fun ω : EdgeConfig r ℕ+ ↦ ω e) ⁻¹' {false}) =
      (1 - (p : ℝ)) ^ #S := by
  have hind := (iIndepFun_eval_bernoulliProdMeasure (fun _ : EdgeIndex r ℕ+ ↦ p)).meas_biInter
    (S := S) (s := fun e ↦ (fun ω : EdgeConfig r ℕ+ ↦ ω e) ⁻¹' {false}) fun e _ ↦
      MeasurableSet.preimage (measurableSet_singleton false) (comap_measurable _)
  rw [hypergraphMeasure_def, measureReal_def, bernoulliHomMeasure_def, hind, ENNReal.toReal_prod]
  have hterm : ∀ e ∈ S, (bernoulliProdMeasure (fun _ : EdgeIndex r ℕ+ ↦ p)
      ((fun ω : EdgeConfig r ℕ+ ↦ ω e) ⁻¹' {false})).toReal = 1 - (p : ℝ) := fun e _ ↦ by
    rw [← measureReal_def]
    exact bernoulliProdMeasure_real_eval_false (fun _ : EdgeIndex r ℕ+ ↦ p) e
  rw [Finset.prod_congr rfl hterm, Finset.prod_const]

private def greedyStepEvent (r k : ℕ) : Set (EdgeConfig r ℕ+) := {ω | greedyStepLenAt r ω 1 = k}

private lemma measurableSet_hasEdgeFromLen (r : ℕ) (v : ℕ+) (s : ℕ) :
    MeasurableSet {ω : EdgeConfig r ℕ+ | hasEdgeFromLen r ω v s} := by
  classical
  let ok : EdgeIndex r ℕ+ → Prop := fun e ↦
    v ∈ e.1 ∧ (∀ u ∈ e.1, v ≤ u ∧ (u : ℕ) ≤ (v : ℕ) + s) ∧ ∃ u ∈ e.1, (u : ℕ) = (v : ℕ) + s
  have heq : {ω : EdgeConfig r ℕ+ | hasEdgeFromLen r ω v s} =
      ⋃ e : EdgeIndex r ℕ+, if ok e then (fun ω : EdgeConfig r ℕ+ ↦ ω e) ⁻¹' {true} else ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    refine ⟨fun ⟨e, hv, hbd, hex, hω⟩ ↦ ⟨e, ?_⟩, fun ⟨e, he⟩ ↦ ?_⟩
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hv, hbd, hex⟩ h)]; exact hω
    · by_cases hok : ok e
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hok h)] at he
        exact ⟨e, hok.1, hok.2.1, hok.2.2, he⟩
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hok)] at he; exact False.elim he
  rw [heq]
  exact MeasurableSet.iUnion fun e ↦ by
    split_ifs
    · exact (measurableSet_singleton true).preimage (measurable_pi_apply e)
    · exact MeasurableSet.empty

private lemma measurableSet_greedyStepEvent {r : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    MeasurableSet (greedyStepEvent r k) := by
  by_cases hk : k = 0
  · subst hk
    have heq : greedyStepEvent r 0 = (⋃ s : ℕ, {ω | hasEdgeFromLen r ω 1 s})ᶜ := by
      ext ω; simp only [greedyStepEvent, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion]
      exact greedyStepLenAt_eq_zero_iff hr ω 1
    rw [heq]; exact (MeasurableSet.iUnion fun s ↦ measurableSet_hasEdgeFromLen r 1 s).compl
  · have heq : greedyStepEvent r k =
        {ω | hasEdgeFromLen r ω 1 k} ∩ ⋂ s ∈ Finset.range k, {ω | hasEdgeFromLen r ω 1 s}ᶜ := by
      ext ω; simp only [greedyStepEvent, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        Finset.mem_range, Set.mem_compl_iff]
      exact greedyStepLenAt_eq_iff r ω 1 (Nat.pos_of_ne_zero hk)
    rw [heq]
    exact (measurableSet_hasEdgeFromLen r 1 k).inter (MeasurableSet.iInter fun s ↦
      MeasurableSet.iInter fun _ ↦ (measurableSet_hasEdgeFromLen r 1 s).compl)

private lemma pairwise_disjoint_greedyStepEvent (r : ℕ) :
    Pairwise fun i j ↦ Disjoint (greedyStepEvent r i) (greedyStepEvent r j) := fun _ _ hij ↦
  Set.disjoint_left.mpr fun _ hi hj ↦ hij (hi.symm.trans hj)

private lemma iUnion_greedyStepEvent (r : ℕ) : (⋃ k : ℕ, greedyStepEvent r k) = Set.univ := by
  ext ω; simp [greedyStepEvent]

private lemma hypergraphMeasure_real_greedyStepEvent_zero {r : ℕ} (hr : 2 ≤ r) {p : I}
    (hp : 0 < (p : ℝ)) : (hypergraphMeasure r ℕ+ p).real (greedyStepEvent r 0) = 0 := by
  let pt : ℕ → ℕ → ℕ+ := fun k t ↦ (2 + k * (r - 1) + t).toPNat (by omega)
  let eOf : ℕ → EdgeIndex r ℕ+ := fun k ↦
    ⟨insert (1 : ℕ+) ((Finset.range (r - 1)).image (pt k)), by
      have hnot : (1 : ℕ+) ∉ (Finset.range (r - 1)).image (pt k) := fun hm ↦ by
        rcases Finset.mem_image.mp hm with ⟨t, _, h⟩
        have hv := congrArg PNat.val h; change 2 + k * (r - 1) + t = 1 at hv; omega
      rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective, Finset.card_range]
      · omega
      · intro a b hab; have hv := congrArg PNat.val hab
        change 2 + k * (r - 1) + a = 2 + k * (r - 1) + b at hv; omega⟩
  have heOf_inj : Function.Injective eOf := fun k₁ k₂ heq ↦ by
    have mem_of : ∀ k, pt k 0 ∈ (eOf k).1 := fun k ↦
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩)
    have extract : ∀ a b, pt a 0 ∈ (eOf b).1 → b * (r - 1) ≤ a * (r - 1) := fun a b hin ↦ by
      rcases Finset.mem_insert.mp hin with h1 | himg
      · have hv := congrArg PNat.val h1; change 2 + a * (r - 1) + 0 = 1 at hv; omega
      · rcases Finset.mem_image.mp himg with ⟨t, _, hvt⟩
        have hv := congrArg PNat.val hvt
        change 2 + b * (r - 1) + t = 2 + a * (r - 1) + 0 at hv; omega
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < r - 1)
      (le_antisymm (extract k₂ k₁ (congrArg Subtype.val heq.symm ▸ mem_of k₂))
        (extract k₁ k₂ (congrArg Subtype.val heq ▸ mem_of k₁)))
  have hsub : ∀ K : ℕ, greedyStepEvent r 0 ⊆
      ⋂ e ∈ (Finset.range K).image eOf, (fun ω : EdgeConfig r ℕ+ ↦ ω e) ⁻¹' {false} := by
    intro K ω hω; simp only [Set.mem_iInter, Finset.mem_image, Finset.mem_range, Set.mem_preimage,
      Set.mem_singleton_iff]
    rintro _ ⟨k, _, rfl⟩; by_contra htrue
    have hωt : ω (eOf k) = true := Bool.eq_true_of_not_eq_false htrue
    have hne : (eOf k).1.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
    let M := ((eOf k).1.max' hne : ℕ); have hM1 : 1 ≤ M := (eOf k).1.max' hne |>.2
    exact ((greedyStepLenAt_eq_zero_iff hr ω 1).mp hω) ⟨M - 1,
      ⟨eOf k, Finset.mem_insert_self _ _, fun u hu ↦ ⟨(PNat.coe_le_coe _ _).mp u.2, by
        have hle := (PNat.coe_le_coe _ _).mpr (Finset.le_max' (eOf k).1 u hu)
        change (u : ℕ) ≤ M at hle; change (u : ℕ) ≤ 1 + (M - 1); omega⟩,
        ⟨(eOf k).1.max' hne, Finset.max'_mem _ hne, by change M = 1 + (M - 1); omega⟩, hωt⟩⟩
  have hle : ∀ K : ℕ, (hypergraphMeasure r ℕ+ p).real (greedyStepEvent r 0) ≤ (1 - (p : ℝ)) ^ K :=
    fun K ↦ by
      have h1 := measureReal_mono (μ := hypergraphMeasure r ℕ+ p) (hsub K)
      rwa [hypergraphMeasure_real_forall_false_pnat p ((Finset.range K).image eOf),
        Finset.card_image_of_injective _ heOf_inj, Finset.card_range] at h1
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr p.2.2) (sub_lt_self 1 hp)) hle)
    measureReal_nonneg

private lemma hypergraphMeasure_real_greedyStepEvent_lt_eq_zero {r k : ℕ} (hr : 2 ≤ r)
    (hk0 : 0 < k) (hk : k < r - 1) (p : I) :
    (hypergraphMeasure r ℕ+ p).real (greedyStepEvent r k) = 0 := by
  have hempty : greedyStepEvent r k = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ω hω ↦ by
    obtain ⟨e, _, hbd, _, _⟩ := ((greedyStepLenAt_eq_iff r ω 1 hk0).mp hω).1
    have hsub : e.1.image PNat.val ⊆ Finset.Icc 1 (1 + k) := fun u hu ↦ by
      rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
      exact Finset.mem_Icc.mpr ⟨x.2, (hbd x hx).2⟩
    have hcard := (Finset.card_le_card hsub).trans_eq (Nat.card_Icc _ _)
    rw [Finset.card_image_of_injective _ PNat.coe_injective, e.2] at hcard; omega
  rw [hempty, measureReal_empty]

private lemma hypergraphMeasure_real_greedyStepEvent_eq {r i : ℕ} (hr : 2 ≤ r) (p : I) :
    (hypergraphMeasure r ℕ+ p).real (greedyStepEvent r (r - 1 + i)) =
      (1 - (p : ℝ)) ^ ((r - 2 + i).choose (r - 1)) *
        (1 - (1 - (p : ℝ)) ^ ((r - 2 + i).choose (r - 2))) := by
  let S₁ := edgesFromOneLe r (r + i - 1); let S₂ := edgesFromOneEq r (r + i)
  let A : Set (EdgeConfig r ℕ+) := ⋂ e ∈ S₁, (fun ω : EdgeConfig r ℕ+ ↦ ω e) ⁻¹' {false}
  let B : Set (EdgeConfig r ℕ+) := ⋂ e ∈ S₁ ∪ S₂, (fun ω : EdgeConfig r ℕ+ ↦ ω e) ⁻¹' {false}
  have hB_meas : MeasurableSet B := MeasurableSet.iInter fun e ↦ MeasurableSet.iInter fun _ ↦
    (measurableSet_singleton false).preimage (measurable_pi_apply e)
  have hBA : B ⊆ A := fun ω hω ↦ by
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff, A, B] at hω ⊢
    exact fun e he ↦ hω e (Finset.mem_union_left S₂ he)
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun e he₁ he₂ ↦ by
    rw [mem_edgesFromOneLe_iff (by omega)] at he₁; rw [mem_edgesFromOneEq_iff (by omega)] at he₂
    rcases he₂.2.2 with ⟨v, hv, hveq⟩; have := he₁.2 v hv; omega
  have hAB_eq : greedyStepEvent r (r - 1 + i) = A \ B := by
    ext ω; simp only [greedyStepEvent, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_iInter,
      Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_union, A, B]
    rw [greedyStepLenAt_eq_iff r ω 1 (by omega)]
    refine ⟨fun ⟨⟨e, h1, hbd, ⟨u, hu, hueq⟩, hωe⟩, hmin⟩ ↦ ⟨fun f hf ↦ ?_, fun hall ↦ ?_⟩,
      fun ⟨hS₁, hnot⟩ ↦ ?_⟩
    · rw [mem_edgesFromOneLe_iff (by omega)] at hf
      by_contra htrue; have hωt : ω f = true := Bool.eq_true_of_not_eq_false htrue
      have hne : f.1.Nonempty := ⟨1, hf.1⟩; let M := (f.1.max' hne : ℕ)
      have hM1 : 1 ≤ M := (f.1.max' hne).2
      have hM_lt : M - 1 < r - 1 + i := by
        have := hf.2 _ (Finset.max'_mem _ hne); change M ≤ r + i - 1 at this; omega
      exact hmin (M - 1) hM_lt ⟨f, hf.1, fun v hv ↦ ⟨(PNat.coe_le_coe _ _).mp v.2, by
        have := (PNat.coe_le_coe _ _).mpr (Finset.le_max' _ v hv)
        change (v : ℕ) ≤ M at this; change (v : ℕ) ≤ 1 + (M - 1); omega⟩,
        ⟨f.1.max' hne, Finset.max'_mem _ hne, by change M = 1 + (M - 1); omega⟩, hωt⟩
    · have hf := hall e (Or.inr ((mem_edgesFromOneEq_iff (by omega)).mpr ⟨h1, fun v hv ↦ by
        have := (hbd v hv).2; change (v : ℕ) ≤ 1 + (r - 1 + i) at this; omega,
        ⟨u, hu, by change (u : ℕ) = 1 + (r - 1 + i) at hueq; omega⟩⟩))
      rw [hωe] at hf; cases hf
    · have hexS₂ : ∃ e ∈ S₂, ω e = true := by
        by_contra hfalse; push Not at hfalse
        exact hnot fun e he ↦ he.elim (hS₁ e) fun he₂ ↦ Bool.eq_false_iff.mpr (hfalse e he₂)
      rcases hexS₂ with ⟨e₀, he₀, hωe₀⟩; rw [mem_edgesFromOneEq_iff (by omega)] at he₀
      rcases he₀.2.2 with ⟨u₀, hu₀, hu₀eq⟩
      refine ⟨⟨e₀, he₀.1, fun v hv ↦ ⟨(PNat.coe_le_coe _ _).mp v.2, by
          have := he₀.2.1 v hv; change (v : ℕ) ≤ 1 + (r - 1 + i); omega⟩,
          ⟨u₀, hu₀, by change (u₀ : ℕ) = 1 + (r - 1 + i); omega⟩, hωe₀⟩,
        fun s hs ⟨e, h1, hbd, _, hωe⟩ ↦ ?_⟩
      have hf := hS₁ e ((mem_edgesFromOneLe_iff (by omega)).mpr ⟨h1, fun v hv ↦ by
        have := (hbd v hv).2; change (v : ℕ) ≤ 1 + s at this; omega⟩)
      rw [hωe] at hf; cases hf
  rw [hAB_eq, MeasureTheory.measureReal_sdiff hBA hB_meas,
    hypergraphMeasure_real_forall_false_pnat p S₁,
    hypergraphMeasure_real_forall_false_pnat p (S₁ ∪ S₂), Finset.card_union_of_disjoint hdisj,
    show #S₁ = (r - 2 + i).choose (r - 1) by
      rw [card_edgesFromOneLe (by omega) (by omega)]; congr 1; omega,
    show #S₂ = (r - 2 + i).choose (r - 2) by
      rw [card_edgesFromOneEq hr (by omega)]; congr 1; omega, pow_add]; ring

private lemma tsum_hypergraphMeasure_real_greedyStepEvent {r : ℕ} (hr : 2 ≤ r) (p : I) :
    (∑' k : ℕ, (hypergraphMeasure r ℕ+ p).real (greedyStepEvent r k)) = 1 ∧
      (∑' k : ℕ, (k : ℝ) * (hypergraphMeasure r ℕ+ p).real (greedyStepEvent r k)) =
        expectedGreedyStep r p := by
  let μ := hypergraphMeasure r ℕ+ p
  have hsum_meas : (∑' k : ℕ, μ (greedyStepEvent r k)) = 1 := by
    rw [← measure_iUnion (pairwise_disjoint_greedyStepEvent r) (measurableSet_greedyStepEvent hr),
      iUnion_greedyStepEvent, measure_univ]
  have htsum1 : (∑' k : ℕ, μ.real (greedyStepEvent r k)) = 1 := by
    have h1 := ENNReal.tsum_toReal_eq (fun k ↦ measure_ne_top μ (greedyStepEvent r k))
    simp_rw [measureReal_def]; rw [← h1, hsum_meas]; simp
  refine ⟨htsum1, ?_⟩
  have hsumm_shift : Summable (fun i : ℕ ↦ ((r + i - 1 : ℕ) : ℝ) *
      μ.real (greedyStepEvent r (r - 1 + i))) := by
    have heq : (fun i : ℕ ↦ ((r + i - 1 : ℕ) : ℝ) * μ.real (greedyStepEvent r (r - 1 + i))) =
        fun i : ℕ ↦ ((r + i - 1 : ℕ) : ℝ) * (1 - (p : ℝ)) ^ ((r - 2 + i).choose (r - 1)) *
          (1 - (1 - (p : ℝ)) ^ ((r - 2 + i).choose (r - 2))) := by
      ext i; rw [hypergraphMeasure_real_greedyStepEvent_eq hr p]; ring
    rw [heq]; exact summable_expectedGreedyStep_series hr p
  have hsumm_all : Summable (fun k : ℕ ↦ (k : ℝ) * μ.real (greedyStepEvent r k)) := by
    rw [← summable_nat_add_iff (r - 1)]
    exact hsumm_shift.congr fun i ↦ by rw [add_comm i (r - 1)]; congr 1; congr 1; omega
  rw [← hsumm_all.sum_add_tsum_nat_add (r - 1)]
  have hhead : ∑ k ∈ Finset.range (r - 1), (k : ℝ) * μ.real (greedyStepEvent r k) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp
      · rw [hypergraphMeasure_real_greedyStepEvent_lt_eq_zero hr hkpos (Finset.mem_range.mp hk) p,
          mul_zero]
  rw [hhead, zero_add, expectedGreedyStep_eq_tsum hr p]
  exact tsum_congr fun i ↦ by
    rw [add_comm i (r - 1), hypergraphMeasure_real_greedyStepEvent_eq hr p,
      show r - 1 + i = r + i - 1 by omega]; ring

private lemma greedyCountFrom_decomp {r : ℕ} (hr : 2 ≤ r) (m : ℕ) :
    (fun ω : EdgeConfig r ℕ+ ↦ (greedyCountFrom r ω 1 m : ℝ)) =
      fun ω ↦ ∑ k ∈ Finset.Icc 1 m,
        (greedyStepEvent r k).indicator
          (fun ω ↦ 1 + (greedyCountFrom r (shiftConfig k ω) 1 (m - k) : ℝ)) ω := by
  classical
  ext ω; by_cases hmem : ∃ k ∈ Finset.Icc 1 m, ω ∈ greedyStepEvent r k
  · rcases hmem with ⟨k₀, hk₀, hωk₀⟩
    rw [Finset.sum_eq_single k₀]
    · rw [Set.indicator_of_mem hωk₀]
      have hk0_pos : 0 < k₀ := (Finset.mem_Icc.mp hk₀).1
      have hk0_le : k₀ ≤ m := (Finset.mem_Icc.mp hk₀).2
      have hs : greedyStepLenAt r ω 1 = k₀ := hωk₀
      rw [greedyCountFrom_def, dite_eq_left ⟨hs.symm ▸ hk0_pos, hs.symm ▸ hk0_le⟩]
      have h1s : (1 : ℕ+) + (greedyStepLenAt r ω 1).toPNat (hs.symm ▸ hk0_pos) =
          shiftPNat k₀ 1 :=
        PNat.eq (by change 1 + greedyStepLenAt r ω 1 = 1 + k₀; omega)
      rw [h1s, greedyCountFrom_shift hr ω k₀ (m - greedyStepLenAt r ω 1) 1, hs]; push_cast; ring
    · intro j _ hjk
      exact Set.indicator_of_notMem (Set.disjoint_left.mp
        (pairwise_disjoint_greedyStepEvent r hjk.symm) hωk₀) _
    · intro hk₀'; exact absurd hk₀ hk₀'
  · push Not at hmem
    have h0 : greedyCountFrom r ω 1 m = 0 := by
      rw [greedyCountFrom_def]
      exact dite_eq_right_iff.mpr fun ⟨hpos, hle⟩ ↦
        absurd (rfl : greedyStepLenAt r ω 1 = greedyStepLenAt r ω 1)
          (hmem (greedyStepLenAt r ω 1) (Finset.mem_Icc.mpr ⟨hpos, hle⟩))
    rw [h0, Nat.cast_zero, Finset.sum_eq_zero]
    intro k hk; exact Set.indicator_of_notMem (hmem k hk) _

private lemma measurable_greedyCountFrom {r : ℕ} (hr : 2 ≤ r) (m : ℕ) :
    Measurable (fun ω : EdgeConfig r ℕ+ ↦ (greedyCountFrom r ω 1 m : ℝ)) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rw [greedyCountFrom_decomp hr m]
    refine Finset.measurable_sum _ fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1; have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
    have hshift_meas : Measurable (shiftConfig (r := r) k) :=
      Measurable.of_eval fun e ↦ measurable_pi_apply (shiftEdgeIndex k e)
    exact (measurable_const.add ((ih (m - k) (by omega)).comp hshift_meas)).indicator
      (measurableSet_greedyStepEvent hr k)

private lemma integral_greedyCountFrom_eq {r : ℕ} (hr : 2 ≤ r) (p : I) (m : ℕ) :
    ∫ ω, (greedyCountFrom r ω 1 m : ℝ) ∂hypergraphMeasure r ℕ+ p =
      ∑ k ∈ Finset.Icc 1 m, (hypergraphMeasure r ℕ+ p).real (greedyStepEvent r k) *
        (1 + ∫ ω, (greedyCountFrom r ω 1 (m - k) : ℝ) ∂hypergraphMeasure r ℕ+ p) := by
  classical
  let μ := hypergraphMeasure r ℕ+ p
  have hbd_int : ∀ k : ℕ, Integrable (fun ω : EdgeConfig r ℕ+ ↦
      (greedyCountFrom r ω 1 k : ℝ)) μ := fun k ↦
    (integrable_const (k : ℝ)).mono' (measurable_greedyCountFrom hr k).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast greedyCountFrom_le r ω k 1)
  rw [greedyCountFrom_decomp hr m, integral_finsetSum _ fun k _ ↦ by
    have hshift_meas : Measurable (shiftConfig (r := r) k) :=
      Measurable.of_eval fun e ↦ measurable_pi_apply (shiftEdgeIndex k e)
    exact (integrable_const (1 + ((m - k : ℕ) : ℝ))).mono'
      ((measurable_const.add ((measurable_greedyCountFrom hr (m - k)).comp hshift_meas)).indicator
        (measurableSet_greedyStepEvent hr k)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, Set.indicator_apply]; split_ifs
        · rw [abs_of_nonneg (by positivity)]
          have : (greedyCountFrom r (shiftConfig k ω) 1 (m - k) : ℝ) ≤ ((m - k : ℕ) : ℝ) := by
            exact_mod_cast greedyCountFrom_le r (shiftConfig k ω) (m - k) 1
          linarith
        · rw [abs_zero]; positivity)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkpos : 0 < k := (Finset.mem_Icc.mp hk).1
  let ind : EdgeConfig r ℕ+ → ℝ := (greedyStepEvent r k).indicator (fun _ ↦ 1)
  have hind_eq : ∀ ω, (greedyStepEvent r k).indicator
      (fun ω ↦ 1 + (greedyCountFrom r (shiftConfig k ω) 1 (m - k) : ℝ)) ω =
      ind ω + ind ω * (greedyCountFrom r (shiftConfig k ω) 1 (m - k) : ℝ) := fun ω ↦ by
    by_cases hω : ω ∈ greedyStepEvent r k <;> simp [ind, hω]
  have hshift_meas : Measurable (shiftConfig (r := r) k) :=
    Measurable.of_eval fun e ↦ measurable_pi_apply (shiftEdgeIndex k e)
  have hmp := measurePreserving_shiftConfig (r := r) k p
  have hshift_int : Integrable (fun ω ↦ (greedyCountFrom r (shiftConfig k ω) 1 (m - k) : ℝ)) μ :=
    hmp.integrable_comp_of_integrable (hbd_int (m - k))
  have hind1_int : Integrable ind μ :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_greedyStepEvent hr k)
  have hmul_int : Integrable (fun ω ↦
      ind ω * (greedyCountFrom r (shiftConfig k ω) 1 (m - k) : ℝ)) μ :=
    (integrable_const ((m - k : ℕ) : ℝ)).mono'
      (hind1_int.aestronglyMeasurable.mul
        ((measurable_greedyCountFrom hr (m - k)).comp hshift_meas).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]; dsimp only [ind]; rw [Set.indicator_apply]; split_ifs
        · rw [one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          exact_mod_cast greedyCountFrom_le r (shiftConfig k ω) (m - k) 1
        · simp)
  simp_rw [hind_eq]; rw [integral_add hind1_int hmul_int]
  have hind1_val : ∫ a, ind a ∂μ = μ.real (greedyStepEvent r k) :=
    integral_indicator_one (measurableSet_greedyStepEvent hr k)
  let S : Set (EdgeIndex r ℕ+) := {e | (1 : ℕ+) ∈ e.1}
  let T : Set (EdgeIndex r ℕ+) := {e | ∀ u ∈ e.1, 1 + k ≤ (u : ℕ)}
  have hST : Disjoint S T := Set.disjoint_left.mpr fun e heS heT ↦ by
    have := heT 1 heS; change 1 + k ≤ 1 at this; omega
  let hasSlice : (S → Bool) → ℕ → Prop := fun u s ↦
    ∃ e : S, (∀ x ∈ e.1.1, (x : ℕ) ≤ 1 + s) ∧ (∃ x ∈ e.1.1, (x : ℕ) = 1 + s) ∧ u e = true
  have hhasSlice_iff : ∀ (ω : EdgeConfig r ℕ+) (s : ℕ),
      hasEdgeFromLen r ω 1 s ↔ hasSlice (S.domRestrict ω) s := fun ω s ↦
    ⟨fun ⟨e, h1, hbd, hex, hω⟩ ↦ ⟨⟨e, h1⟩, fun x hx ↦ (hbd x hx).2, hex, hω⟩,
     fun ⟨e, hbd, hex, hω⟩ ↦ ⟨e.1, e.2, fun x hx ↦ ⟨(PNat.coe_le_coe _ _).mp x.2, hbd x hx⟩,
       hex, hω⟩⟩
  let Eslice : Set (S → Bool) := {u | hasSlice u k ∧ ∀ s < k, ¬ hasSlice u s}
  have hEslice_meas : MeasurableSet Eslice := by
    have hm_s : ∀ s : ℕ, MeasurableSet {u : S → Bool | hasSlice u s} := fun s ↦ by
      let ok : S → Prop := fun e ↦ (∀ x ∈ e.1.1, (x : ℕ) ≤ 1 + s) ∧ ∃ x ∈ e.1.1, (x : ℕ) = 1 + s
      have heq : {u : S → Bool | hasSlice u s} =
          ⋃ e : S, if ok e then (fun u : S → Bool ↦ u e) ⁻¹' {true} else ∅ := by
        ext u; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
        refine ⟨fun ⟨e, hbd, hex, hu⟩ ↦ ⟨e, ?_⟩, fun ⟨e, he⟩ ↦ ?_⟩
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hbd, hex⟩ h]; exact hu
        · by_cases hok : ok e
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hok h] at he; exact ⟨e, hok.1, hok.2, he⟩
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hok] at he; exact False.elim he
      rw [heq]; exact MeasurableSet.iUnion fun e ↦ by
        split_ifs
        · exact (measurableSet_singleton true).preimage (measurable_pi_apply e)
        · exact MeasurableSet.empty
    have hEeq : Eslice =
        {u | hasSlice u k} ∩ ⋂ s ∈ Finset.range k, {u | hasSlice u s}ᶜ := by ext u; simp [Eslice]
    rw [hEeq]; exact (hm_s k).inter (MeasurableSet.iInter fun s ↦
      MeasurableSet.iInter fun _ ↦ (hm_s s).compl)
  have hpre_E : greedyStepEvent r k = S.domRestrict ⁻¹' Eslice := by
    ext ω; simp only [greedyStepEvent, Set.mem_ofPred_eq, Set.mem_preimage, Eslice]
    rw [greedyStepLenAt_eq_iff r ω 1 hkpos]; simp only [hhasSlice_iff]
  let shiftLift : (T → Bool) → EdgeConfig r ℕ+ := fun z e ↦
    z ⟨shiftEdgeIndex k e, fun u hu ↦ by
      rcases Finset.mem_map.mp hu with ⟨y, _, hyu⟩; change shiftPNat k y = u at hyu; subst hyu
      have hy0 : 1 ≤ (y : ℕ) := y.2; rw [coe_shiftPNat]; omega⟩
  have hshiftLift_meas : Measurable shiftLift := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hμ : μ = bernoulliProdMeasure (fun _ : EdgeIndex r ℕ+ ↦ p) := by
    rw [show μ = hypergraphMeasure r ℕ+ p from rfl, hypergraphMeasure_def, bernoulliHomMeasure_def]
  have hindep : IndepFun ind (fun ω ↦ (greedyCountFrom r (shiftConfig k ω) 1 (m - k) : ℝ)) μ := by
    have hf1 : ind = (Eslice.indicator (fun _ ↦ (1 : ℝ))) ∘ S.domRestrict := by
      ext ω; dsimp only [ind]; rw [hpre_E]; rfl
    have hf2 : (fun ω : EdgeConfig r ℕ+ ↦ (greedyCountFrom r (shiftConfig k ω) 1 (m - k) : ℝ)) =
        (fun z : T → Bool ↦ (greedyCountFrom r (shiftLift z) 1 (m - k) : ℝ)) ∘
          T.domRestrict := rfl
    rw [hf1, hf2, hμ]
    exact (indepFun_domRestrict_bernoulliProdMeasure (fun _ : EdgeIndex r ℕ+ ↦ p) hST).comp
      ((measurable_const (a := (1 : ℝ))).indicator hEslice_meas)
      ((measurable_greedyCountFrom hr (m - k)).comp hshiftLift_meas)
  have hmul_eq : ∫ a, ind a * (greedyCountFrom r (shiftConfig k a) 1 (m - k) : ℝ) ∂μ =
      (∫ a, ind a ∂μ) * ∫ a, (greedyCountFrom r (shiftConfig k a) 1 (m - k) : ℝ) ∂μ :=
    hindep.integral_mul_eq_mul_integral hind1_int.aestronglyMeasurable
      hshift_int.aestronglyMeasurable
  have hshift_eq : ∫ a, (greedyCountFrom r (shiftConfig k a) 1 (m - k) : ℝ) ∂μ =
      ∫ ω, (greedyCountFrom r ω 1 (m - k) : ℝ) ∂μ := by
    change ∫ a, (fun ω ↦ (greedyCountFrom r ω 1 (m - k) : ℝ)) (shiftConfig k a) ∂μ = _
    rw [← integral_map hmp.measurable.aemeasurable
      (measurable_greedyCountFrom hr (m - k)).aestronglyMeasurable, hmp.map_eq]
  rw [hmul_eq, hind1_val, hshift_eq]; ring

/-- **Wald's strict lower bound for GREEDY** (`L542–549`): for `2 ≤ r`, `0 < p`, and `1 ≤ n`,
`(n - 1 : ℝ) < (𝔼[greedyCountFrom r · 1 (n - 1)] + 1) * expectedGreedyStep r p`. -/
theorem wald_greedyCountFrom_lt {r n : ℕ} (hr : 2 ≤ r) {p : I} (hp : 0 < (p : ℝ)) (hn : 1 ≤ n) :
    (n - 1 : ℝ) <
      ((∫ ω, (greedyCountFrom r ω 1 (n - 1) : ℝ) ∂hypergraphMeasure r ℕ+ p) + 1) *
        expectedGreedyStep r p := by
  let μ := hypergraphMeasure r ℕ+ p
  have hgen : ∀ m : ℕ, (m : ℝ) <
      ((∫ ω, (greedyCountFrom r ω 1 m : ℝ) ∂μ) + 1) * expectedGreedyStep r p := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      obtain ⟨htsum_one, htsum_ex⟩ := tsum_hypergraphMeasure_real_greedyStepEvent hr p
      have hEm := integral_greedyCountFrom_eq hr p m
      let q : ℕ → ℝ := fun k ↦ μ.real (greedyStepEvent r k)
      let g : ℕ → ℝ := fun k ↦
        if k = 0 then 0
        else if k ≤ m then (1 + ∫ ω, (greedyCountFrom r ω 1 (m - k) : ℝ) ∂μ) *
            expectedGreedyStep r p + (k : ℝ)
        else (k : ℝ)
      have hq_nn : ∀ k, 0 ≤ q k := fun _ ↦ measureReal_nonneg
      have hq0 : q 0 = 0 := hypergraphMeasure_real_greedyStepEvent_zero hr hp
      have hsumm_q : Summable q := by
        by_contra hns; rw [tsum_eq_zero_of_not_summable hns] at htsum_one; norm_num at htsum_one
      have hsumm_ex : Summable (fun k : ℕ ↦ (k : ℝ) * q k) := by
        by_contra hns; rw [tsum_eq_zero_of_not_summable hns] at htsum_ex
        obtain ⟨c₁, _, hc₁, _, hbd⟩ := exists_const_le_expectedGreedyStep_le hr
        linarith [div_pos hc₁ (Real.rpow_pos_of_pos hp (1 / ((r : ℝ) - 1))), (hbd p hp).1]
      have hsplit : (fun k : ℕ ↦ q k * g k) =
          fun k : ℕ ↦ (if k ∈ Finset.Icc 1 m then
              q k * (1 + ∫ ω, (greedyCountFrom r ω 1 (m - k) : ℝ) ∂μ) *
                expectedGreedyStep r p else 0) + (k : ℝ) * q k := by
        ext k
        by_cases hk0 : k = 0
        · simp [hk0, g, hq0]
        · by_cases hkm : k ≤ m
          · have hkI : k ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hk0, hkm⟩
            simp only [g, hk0, hkm, hkI, ↓reduceIte]; ring
          · have hkI : k ∉ Finset.Icc 1 m := fun h ↦ hkm (Finset.mem_Icc.mp h).2
            simp only [g, hk0, hkm, hkI, ↓reduceIte, zero_add]; ring
      have hsumm_fin : Summable (fun k : ℕ ↦ if k ∈ Finset.Icc 1 m then
          q k * (1 + ∫ ω, (greedyCountFrom r ω 1 (m - k) : ℝ) ∂μ) *
            expectedGreedyStep r p else 0) :=
        summable_of_ne_finset_zero (s := Finset.Icc 1 m) fun _ hk ↦ by simp [hk]
      have hsumm_qg : Summable (fun k : ℕ ↦ q k * g k) := hsplit ▸ hsumm_fin.add hsumm_ex
      have hsum_qg : ∑' k : ℕ, q k * g k =
          ((∫ ω, (greedyCountFrom r ω 1 m : ℝ) ∂μ) + 1) * expectedGreedyStep r p := by
        have hts : ∑' k : ℕ, (if k ∈ Finset.Icc 1 m then
              q k * (1 + ∫ ω, (greedyCountFrom r ω 1 (m - k) : ℝ) ∂μ) *
                expectedGreedyStep r p else 0) =
            ∑ k ∈ Finset.Icc 1 m, q k * (1 + ∫ ω, (greedyCountFrom r ω 1 (m - k) : ℝ) ∂μ) *
              expectedGreedyStep r p :=
          (tsum_eq_sum (s := Finset.Icc 1 m) fun _ hk ↦ by simp [hk]).trans
            (Finset.sum_congr rfl fun _ hk ↦ ite_eq_left_iff.mpr fun h ↦ absurd hk h)
        rw [hsplit, hsumm_fin.tsum_add hsumm_ex, hts, ← Finset.sum_mul, ← hEm, htsum_ex]; ring
      have hpt_le : ∀ k : ℕ, q k * (m : ℝ) ≤ q k * g k := fun k ↦ by
        rcases eq_or_ne k 0 with rfl | hk0
        · simp [hq0]
        · refine mul_le_mul_of_nonneg_left ?_ (hq_nn k)
          dsimp only [g]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk0]
          split_ifs with hkm
          · have ihm := ih (m - k) (by omega); rw [Nat.cast_sub hkm] at ihm; linarith
          · exact_mod_cast (by omega : m ≤ k)
      obtain ⟨k₀, hk₀⟩ : ∃ k : ℕ, 0 < q k := by
        by_contra hno; push Not at hno
        have h0' : ∀ k, q k = 0 := fun k ↦ le_antisymm (hno k) (hq_nn k)
        change (∑' k : ℕ, q k) = 1 at htsum_one; simp_rw [h0', tsum_zero] at htsum_one
        exact one_ne_zero htsum_one.symm
      have hk₀_ne : k₀ ≠ 0 := fun h ↦ by subst h; linarith [hq0]
      have hk₀_lt : q k₀ * (m : ℝ) < q k₀ * g k₀ := by
        refine mul_lt_mul_of_pos_left ?_ hk₀
        dsimp only [g]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk₀_ne]
        split_ifs with hkm
        · have ihm := ih (m - k₀) (by omega); rw [Nat.cast_sub hkm] at ihm; linarith
        · exact_mod_cast (by omega : m < k₀)
      calc (m : ℝ) = (∑' k : ℕ, q k) * (m : ℝ) := by rw [htsum_one, one_mul]
        _ = ∑' k : ℕ, q k * (m : ℝ) := tsum_mul_right.symm
        _ < ∑' k : ℕ, q k * g k := (hsumm_q.mul_right (m : ℝ)).tsum_lt_tsum hpt_le hk₀_lt hsumm_qg
        _ = ((∫ ω, (greedyCountFrom r ω 1 m : ℝ) ∂μ) + 1) * expectedGreedyStep r p := hsum_qg
  simpa only [Nat.cast_sub hn, Nat.cast_one] using hgen (n - 1)

private lemma add_choose_ge_choose_add {k : ℕ} (hk : 1 ≤ k) (m t : ℕ) :
    m.choose k + t.choose k ≤ (m + t).choose k := by
  classical
  let A : Finset (Fin (m + t)) := Finset.univ.image (Fin.castAdd t)
  let B : Finset (Fin (m + t)) := Finset.univ.image (Fin.natAdd m)
  have hdisj_AB : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB ↦ by
    rcases Finset.mem_image.mp hxA with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hxB with ⟨j, _, hj⟩
    have hv := congrArg Fin.val hj; dsimp at hv; omega
  have hdisj : Disjoint (A.powersetCard k) (B.powersetCard k) :=
    Finset.disjoint_left.mpr fun s hsA hsB ↦ by
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hsA).2]; omega)
      exact Finset.disjoint_left.mp hdisj_AB
        ((Finset.mem_powersetCard.mp hsA).1 hx) ((Finset.mem_powersetCard.mp hsB).1 hx)
  have hsub : A.powersetCard k ∪ B.powersetCard k ⊆
      (Finset.univ : Finset (Fin (m + t))).powersetCard k :=
    Finset.union_subset
      (Finset.powersetCard_mono (Finset.subset_univ A))
      (Finset.powersetCard_mono (Finset.subset_univ B))
  have hcA : #A = m := by
    rw [Finset.card_image_of_injective _ (Fin.castAdd_injective m t), Finset.card_univ,
      Fintype.card_fin]
  have hcB : #B = t := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Fin.ext
        (by have hv := congrArg Fin.val h; dsimp at hv; omega)),
      Finset.card_univ, Fintype.card_fin]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_powersetCard, Finset.card_powersetCard,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, hcA, hcB] at hcard
  exact hcard

private lemma add_le_add_choose {k : ℕ} (hk : 1 ≤ k) :
    ∀ a : ℕ, a + 1 ≤ (a + k).choose k
  | 0 => by simp
  | a + 1 => by
    have ih := add_le_add_choose hk a
    have hk_eq : k = (k - 1) + 1 := by omega
    have hch : (a + 1 + k).choose k = (a + k).choose (k - 1) + (a + k).choose k := by
      rw [show a + 1 + k = (a + k) + 1 by omega]
      conv_lhs => rw [hk_eq]
      rw [Nat.choose_succ_succ', ← hk_eq]
    have hpos : 1 ≤ (a + k).choose (k - 1) := Nat.choose_pos (by omega)
    omega

private noncomputable def greedyStepSurvival (r : ℕ) (p : I) (k : ℕ) : ℝ :=
  (1 - (p : ℝ)) ^ (k.choose (r - 1))

private lemma greedyStepSurvival_nonneg (r : ℕ) (p : I) (k : ℕ) :
    0 ≤ greedyStepSurvival r p k :=
  pow_nonneg (sub_nonneg.mpr p.2.2) _

private lemma greedyStepEvent_survival_sub {r : ℕ} (hr : 2 ≤ r) (p : I) (k : ℕ) :
    (hypergraphMeasure r ℕ+ p).real (greedyStepEvent r (k + 1)) =
      greedyStepSurvival r p k - greedyStepSurvival r p (k + 1) := by
  rcases lt_or_ge (k + 1) (r - 1) with hlt | hge
  · rw [hypergraphMeasure_real_greedyStepEvent_lt_eq_zero hr (Nat.succ_pos k) hlt p]
    simp only [greedyStepSurvival]
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega), sub_self]
  · obtain ⟨i, hi⟩ : ∃ i, k + 1 = r - 1 + i := ⟨k + 1 - (r - 1), by omega⟩
    rw [hi, hypergraphMeasure_real_greedyStepEvent_eq hr p]
    have hk_eq : k = r - 2 + i := by omega
    simp only [greedyStepSurvival]; rw [hk_eq]
    have hch : (r - 1 + i).choose (r - 1) =
        (r - 2 + i).choose (r - 1) + (r - 2 + i).choose (r - 2) := by
      have h1 : r - 1 + i = (r - 2 + i) + 1 := by omega
      have h2 : r - 1 = (r - 2) + 1 := by omega
      rw [h1, h2, Nat.choose_succ_succ', ← h2, add_comm]
    rw [hch, pow_add]; ring

private lemma summable_greedyStepSurvival {r : ℕ} (hr : 2 ≤ r) {p : I} (hp : 0 < (p : ℝ)) :
    Summable (greedyStepSurvival r p) ∧
      Tendsto (greedyStepSurvival r p) atTop (nhds 0) ∧
      ∀ m : ℕ, Tendsto (fun K : ℕ ↦ (K : ℝ) * greedyStepSurvival r p (m + K)) atTop (nhds 0) := by
  have h1p_nn : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have h1p_lt : 1 - (p : ℝ) < 1 := sub_lt_self 1 hp
  have hub : ∀ j : ℕ, greedyStepSurvival r p (r - 1 + j) ≤ (1 - (p : ℝ)) ^ (j + 1) := fun j ↦
    pow_le_pow_of_le_one h1p_nn (sub_le_self 1 p.2.1)
      (by simpa [Nat.add_comm] using add_le_add_choose (k := r - 1) (by omega) j)
  have hsumm : Summable (greedyStepSurvival r p) := by
    rw [← summable_nat_add_iff (r - 1)]
    exact ((summable_geometric_of_lt_one h1p_nn h1p_lt).comp_injective
      (add_left_injective 1)).of_nonneg_of_le (fun j ↦ greedyStepSurvival_nonneg r p _)
        fun j ↦ by simpa [add_comm] using hub j
  have hlim : Tendsto (greedyStepSurvival r p) atTop (nhds 0) := by
    have htail : Tendsto (fun j : ℕ ↦ greedyStepSurvival r p (r - 1 + j)) atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        ((tendsto_pow_atTop_nhds_zero_of_lt_one h1p_nn h1p_lt).comp (tendsto_add_atTop_nat 1))
        (Eventually.of_forall fun j ↦ greedyStepSurvival_nonneg r p _) (Eventually.of_forall hub)
    exact (tendsto_add_atTop_iff_nat (r - 1)).mp (by simpa [Nat.add_comm] using htail)
  refine ⟨hsumm, hlim, fun m ↦ ?_⟩
  have hbd : ∀ᶠ K : ℕ in atTop,
      (K : ℝ) * greedyStepSurvival r p (m + K) ≤ (K : ℝ) * (1 - (p : ℝ)) ^ (K - (r - 1)) := by
    filter_upwards [eventually_ge_atTop (r - 1)] with K hK
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg K)
    have hch : K - (r - 1) ≤ (m + K).choose (r - 1) := by
      have := add_le_add_choose (k := r - 1) (by omega) (m + K - (r - 1))
      have h1 : m + K - (r - 1) + (r - 1) = m + K := by omega
      rw [h1] at this; omega
    exact pow_le_pow_of_le_one h1p_nn (sub_le_self 1 p.2.1) hch
  have hgeom : Tendsto (fun K : ℕ ↦ ((K + (r - 1) : ℕ) : ℝ) * (1 - (p : ℝ)) ^ K)
      atTop (nhds 0) := by
    have h1 := tendsto_self_mul_const_pow_of_abs_lt_one (r := 1 - (p : ℝ))
      (abs_lt.mpr ⟨by linarith [p.2.2], h1p_lt⟩)
    have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one h1p_nn h1p_lt).const_mul ((r - 1 : ℕ) : ℝ)
    simpa [add_mul] using h1.add h2
  have hgeom' : Tendsto (fun K : ℕ ↦ (K : ℝ) * (1 - (p : ℝ)) ^ (K - (r - 1))) atTop (nhds 0) :=
    (tendsto_add_atTop_iff_nat (r - 1)).mp (by simpa [add_comm] using hgeom)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgeom'
    (Eventually.of_forall fun K ↦ mul_nonneg (Nat.cast_nonneg K) (greedyStepSurvival_nonneg r p _))
    hbd

private lemma abel_sum_greedyStepEvent {r : ℕ} (hr : 2 ≤ r) (p : I) (m K : ℕ) :
    ∑ j ∈ Finset.range K,
        ((j + 1 : ℕ) : ℝ) * (hypergraphMeasure r ℕ+ p).real (greedyStepEvent r (m + 1 + j)) =
      (∑ j ∈ Finset.range K, greedyStepSurvival r p (m + j)) -
        (K : ℝ) * greedyStepSurvival r p (m + K) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ,
      show m + 1 + K = (m + K) + 1 by omega, greedyStepEvent_survival_sub hr p (m + K),
      Nat.cast_succ]
    ring

private lemma summable_greedyStepEvent_prob_and_ex {r : ℕ} (hr : 2 ≤ r) {p : I} (hp : 0 < (p : ℝ)) :
    Summable (fun k : ℕ ↦ (hypergraphMeasure r ℕ+ p).real (greedyStepEvent r k)) ∧
      Summable (fun k : ℕ ↦ (k : ℝ) * (hypergraphMeasure r ℕ+ p).real (greedyStepEvent r k)) := by
  obtain ⟨htsum_one, htsum_ex⟩ := tsum_hypergraphMeasure_real_greedyStepEvent hr p
  refine ⟨?_, ?_⟩
  · by_contra hns; rw [tsum_eq_zero_of_not_summable hns] at htsum_one; norm_num at htsum_one
  · by_contra hns; rw [tsum_eq_zero_of_not_summable hns] at htsum_ex
    obtain ⟨c₁, _, hc₁, _, hbd⟩ := exists_const_le_expectedGreedyStep_le hr
    linarith [div_pos hc₁ (Real.rpow_pos_of_pos hp (1 / ((r : ℝ) - 1))), (hbd p hp).1]

private lemma expectedGreedyStep_eq_tsum_survival {r : ℕ} (hr : 2 ≤ r) {p : I}
    (hp : 0 < (p : ℝ)) :
    expectedGreedyStep r p = ∑' j : ℕ, greedyStepSurvival r p j := by
  obtain ⟨_, htsum_ex⟩ := tsum_hypergraphMeasure_real_greedyStepEvent hr p
  have hq0 := hypergraphMeasure_real_greedyStepEvent_zero hr hp
  obtain ⟨_, hsumm_ex⟩ := summable_greedyStepEvent_prob_and_ex hr hp
  obtain ⟨hS_summ, _, hKS⟩ := summable_greedyStepSurvival hr hp
  have hs1 : Summable (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) *
      (hypergraphMeasure r ℕ+ p).real (greedyStepEvent r (1 + j))) := by
    simpa only [add_comm 1] using (summable_nat_add_iff 1).mpr hsumm_ex
  have hshift_ex : (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) *
      (hypergraphMeasure r ℕ+ p).real (greedyStepEvent r (1 + j))) = expectedGreedyStep r p := by
    have h0 := hsumm_ex.tsum_eq_zero_add
    simpa [hq0, add_comm 1] using h0.symm.trans htsum_ex
  have hpartS : Tendsto (fun K : ℕ ↦ (∑ j ∈ Finset.range K, greedyStepSurvival r p (0 + j)) -
      (K : ℝ) * greedyStepSurvival r p (0 + K)) atTop
      (nhds (∑' j : ℕ, greedyStepSurvival r p j)) := by
    simpa only [zero_add, sub_zero] using hS_summ.tendsto_sum_tsum_nat.sub (hKS 0)
  have hpartS' : Tendsto (fun K : ℕ ↦ ∑ j ∈ Finset.range K, ((j + 1 : ℕ) : ℝ) *
      (hypergraphMeasure r ℕ+ p).real (greedyStepEvent r (1 + j)))
      atTop (nhds (∑' j : ℕ, greedyStepSurvival r p j)) := by
    simpa only [abel_sum_greedyStepEvent hr p 0, zero_add] using hpartS
  rw [← hshift_ex]
  exact tendsto_nhds_unique hs1.tendsto_sum_tsum_nat hpartS'

private lemma greedyStepEvent_tail_sum {r : ℕ} (hr : 2 ≤ r) {p : I} (hp : 0 < (p : ℝ)) (m : ℕ) :
    (∑' j : ℕ, (hypergraphMeasure r ℕ+ p).real (greedyStepEvent r (m + 1 + j))) =
        greedyStepSurvival r p m ∧
      (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) *
          (hypergraphMeasure r ℕ+ p).real (greedyStepEvent r (m + 1 + j))) ≤
        greedyStepSurvival r p m * expectedGreedyStep r p := by
  obtain ⟨hsumm_q, hsumm_ex⟩ := summable_greedyStepEvent_prob_and_ex hr hp
  obtain ⟨hS_summ, hS_lim, _⟩ := summable_greedyStepSurvival hr hp
  have hsumm_qm : Summable (fun j : ℕ ↦
      (hypergraphMeasure r ℕ+ p).real (greedyStepEvent r (m + 1 + j))) := by
    simpa only [add_comm (m + 1)] using (summable_nat_add_iff (m + 1)).mpr hsumm_q
  have htail_q : (∑' j : ℕ, (hypergraphMeasure r ℕ+ p).real (greedyStepEvent r (m + 1 + j))) =
      greedyStepSurvival r p m := by
    refine tendsto_nhds_unique hsumm_qm.tendsto_sum_tsum_nat ?_
    have hsum_S : ∀ K : ℕ,
        ∑ j ∈ Finset.range K, (hypergraphMeasure r ℕ+ p).real (greedyStepEvent r (m + 1 + j)) =
          greedyStepSurvival r p m - greedyStepSurvival r p (m + K) := fun K ↦ by
      induction K with
      | zero => simp
      | succ K ihK =>
        rw [Finset.sum_range_succ, ihK, show m + 1 + K = (m + K) + 1 by omega,
          greedyStepEvent_survival_sub hr p]
        ring
    simp_rw [hsum_S]
    have hS_lim_m : Tendsto (fun K : ℕ ↦ greedyStepSurvival r p (m + K)) atTop (nhds 0) :=
      (hS_lim.comp (tendsto_add_atTop_nat m)).congr fun K ↦ by
        dsimp only [Function.comp_def]; rw [add_comm]
    simpa only [sub_zero] using (tendsto_const_nhds (x := greedyStepSurvival r p m)).sub hS_lim_m
  have hsumm_m : Summable (fun j : ℕ ↦
      ((j + 1 : ℕ) : ℝ) * (hypergraphMeasure r ℕ+ p).real (greedyStepEvent r (m + 1 + j))) := by
    have hm1 : Summable (fun j : ℕ ↦ ((m + 1 + j : ℕ) : ℝ) *
        (hypergraphMeasure r ℕ+ p).real (greedyStepEvent r (m + 1 + j))) := by
      simpa only [add_comm (m + 1)] using (summable_nat_add_iff (m + 1)).mpr hsumm_ex
    exact (hm1.sub (hsumm_qm.mul_left (m : ℝ))).congr fun j ↦ by
      rw [show (m + 1 + j : ℕ) = m + (j + 1) by omega, Nat.cast_add]; ring
  have hsumm_Sm : Summable (fun j : ℕ ↦ greedyStepSurvival r p (m + j)) := by
    simpa only [add_comm m] using (summable_nat_add_iff m).mpr hS_summ
  have hle_Sm : ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) *
      (hypergraphMeasure r ℕ+ p).real (greedyStepEvent r (m + 1 + j)) ≤
      ∑' j : ℕ, greedyStepSurvival r p (m + j) := by
    refine le_of_tendsto_of_tendsto hsumm_m.tendsto_sum_tsum_nat hsumm_Sm.tendsto_sum_tsum_nat
      (Eventually.of_forall fun K ↦ ?_)
    dsimp only; rw [abel_sum_greedyStepEvent hr p m K]
    exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg K) (greedyStepSurvival_nonneg r p (m + K)))
  have hnbu : ∀ j : ℕ, greedyStepSurvival r p (m + j) ≤
      greedyStepSurvival r p m * greedyStepSurvival r p j := fun j ↦ by
    simp only [greedyStepSurvival, ← pow_add]
    exact pow_le_pow_of_le_one (sub_nonneg.mpr p.2.2) (sub_le_self 1 p.2.1)
      (add_choose_ge_choose_add (by omega) m j)
  refine ⟨htail_q, ?_⟩
  calc ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) *
        (hypergraphMeasure r ℕ+ p).real (greedyStepEvent r (m + 1 + j))
      ≤ ∑' j : ℕ, greedyStepSurvival r p (m + j) := hle_Sm
    _ ≤ ∑' j : ℕ, greedyStepSurvival r p m * greedyStepSurvival r p j :=
        hsumm_Sm.tsum_le_tsum hnbu (hS_summ.mul_left (greedyStepSurvival r p m))
    _ = greedyStepSurvival r p m * expectedGreedyStep r p := by
        rw [tsum_mul_left, ← expectedGreedyStep_eq_tsum_survival hr hp]

/-- **Wald's upper bound for GREEDY via NBU property of `X`** (`L544, L548`): for `2 ≤ r`,
`0 < p`, and `1 ≤ n`, `𝔼[greedyCountFrom r · 1 (n - 1)] * expectedGreedyStep r p ≤ (n - 1 : ℝ)`. -/
theorem wald_greedyCountFrom_le {r n : ℕ} (hr : 2 ≤ r) {p : I} (hp : 0 < (p : ℝ)) (hn : 1 ≤ n) :
    (∫ ω, (greedyCountFrom r ω 1 (n - 1) : ℝ) ∂hypergraphMeasure r ℕ+ p) *
        expectedGreedyStep r p ≤ (n - 1 : ℝ) := by
  let μ := hypergraphMeasure r ℕ+ p
  let q : ℕ → ℝ := fun k ↦ μ.real (greedyStepEvent r k)
  obtain ⟨htsum_one, htsum_ex⟩ := tsum_hypergraphMeasure_real_greedyStepEvent hr p
  have htsum_one' : (∑' k : ℕ, q k) = 1 := htsum_one
  have htsum_ex' : (∑' k : ℕ, (k : ℝ) * q k) = expectedGreedyStep r p := htsum_ex
  have hq0 : q 0 = 0 := hypergraphMeasure_real_greedyStepEvent_zero hr hp
  obtain ⟨hsumm_q, hsumm_ex⟩ := summable_greedyStepEvent_prob_and_ex hr hp
  have hsumm_q' : Summable q := hsumm_q
  have hsumm_ex' : Summable (fun k : ℕ ↦ (k : ℝ) * q k) := hsumm_ex
  have hgen : ∀ m : ℕ,
      (∫ ω, (greedyCountFrom r ω 1 m : ℝ) ∂μ) * expectedGreedyStep r p ≤ (m : ℝ) := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      have hstep : ∑ k ∈ Finset.Icc 1 m,
            q k * (1 + ∫ ω, (greedyCountFrom r ω 1 (m - k) : ℝ) ∂μ) * expectedGreedyStep r p ≤
          ∑ k ∈ Finset.Icc 1 m, q k * (expectedGreedyStep r p + (m : ℝ) - (k : ℝ)) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
        have ihm := ih (m - k) (by omega)
        have hcast : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub hkm
        have h1 : (1 + ∫ ω, (greedyCountFrom r ω 1 (m - k) : ℝ) ∂μ) *
            expectedGreedyStep r p ≤ expectedGreedyStep r p + (m : ℝ) - (k : ℝ) := by
          linarith only [ihm, hcast]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h1 measureReal_nonneg
      obtain ⟨htail_q, htail_le⟩ := greedyStepEvent_tail_sum hr hp m
      have hsumm_qm : Summable (fun j : ℕ ↦ q (m + 1 + j)) := by
        simpa only [add_comm (m + 1)] using (summable_nat_add_iff (m + 1)).mpr hsumm_q'
      have hsumm_exm : Summable (fun j : ℕ ↦ ((m + 1 + j : ℕ) : ℝ) * q (m + 1 + j)) := by
        simpa only [add_comm (m + 1)] using (summable_nat_add_iff (m + 1)).mpr hsumm_ex'
      have hsumm_j1 : Summable (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) * q (m + 1 + j)) :=
        (hsumm_exm.sub (hsumm_qm.mul_left (m : ℝ))).congr fun j ↦ by
          rw [show (m + 1 + j : ℕ) = m + (j + 1) by omega, Nat.cast_add]; ring
      have hIco_eq : Finset.Ico 1 (m + 1) = Finset.Icc 1 m := by
        ext k; simp
      have hIcc_q : ∑ k ∈ Finset.Icc 1 m, q k = 1 - greedyStepSurvival r p m := by
        have hsum := hsumm_q'.sum_add_tsum_nat_add (m + 1)
        have htail_q' : (∑' j : ℕ, q (m + 1 + j)) = greedyStepSurvival r p m := htail_q
        have htail_shift : (∑' j : ℕ, q (j + (m + 1))) = greedyStepSurvival r p m :=
          (tsum_congr fun j ↦ by rw [add_comm j (m + 1)]).trans htail_q'
        rw [htsum_one', Finset.sum_range_eq_add_Ico _ (Nat.succ_pos m), hq0, zero_add,
          hIco_eq, htail_shift] at hsum
        exact eq_sub_of_add_eq hsum
      have hIcc_kq : ∑ k ∈ Finset.Icc 1 m, (k : ℝ) * q k =
          expectedGreedyStep r p - (m : ℝ) * greedyStepSurvival r p m -
            ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * q (m + 1 + j) := by
        have hsum := hsumm_ex'.sum_add_tsum_nat_add (m + 1)
        have hts_split : (∑' j : ℕ, ((j + (m + 1) : ℕ) : ℝ) * q (j + (m + 1))) =
            (m : ℝ) * greedyStepSurvival r p m +
              ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * q (m + 1 + j) := by
          have htail_q' : (∑' j : ℕ, q (m + 1 + j)) = greedyStepSurvival r p m := htail_q
          rw [← htail_q', ← tsum_mul_left, ← (hsumm_qm.mul_left (m : ℝ)).tsum_add hsumm_j1]
          exact tsum_congr fun j ↦ by
            rw [add_comm j (m + 1), show (m + 1 + j : ℕ) = m + (j + 1) by omega, Nat.cast_add]
            ring
        rw [htsum_ex', Finset.sum_range_eq_add_Ico _ (Nat.succ_pos m), Nat.cast_zero, zero_mul,
          zero_add, hIco_eq, hts_split] at hsum
        linarith only [hsum]
      have hsum_id : ∑ k ∈ Finset.Icc 1 m, q k * (expectedGreedyStep r p + (m : ℝ) - (k : ℝ)) =
          (m : ℝ) + ((∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * q (m + 1 + j)) -
            greedyStepSurvival r p m * expectedGreedyStep r p) := by
        have hexp : ∑ k ∈ Finset.Icc 1 m, q k * (expectedGreedyStep r p + (m : ℝ) - (k : ℝ)) =
            (∑ k ∈ Finset.Icc 1 m, q k) * (expectedGreedyStep r p + (m : ℝ)) -
              ∑ k ∈ Finset.Icc 1 m, (k : ℝ) * q k := by
          simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
            ← Finset.sum_mul]
          congr 1; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
        rw [hexp, hIcc_q, hIcc_kq]; ring
      calc (∫ ω, (greedyCountFrom r ω 1 m : ℝ) ∂μ) * expectedGreedyStep r p
          = ∑ k ∈ Finset.Icc 1 m, q k * (1 + ∫ ω, (greedyCountFrom r ω 1 (m - k) : ℝ) ∂μ) *
              expectedGreedyStep r p := by
            rw [integral_greedyCountFrom_eq hr p m, Finset.sum_mul]
        _ ≤ ∑ k ∈ Finset.Icc 1 m, q k * (expectedGreedyStep r p + (m : ℝ) - (k : ℝ)) := hstep
        _ = (m : ℝ) + ((∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * q (m + 1 + j)) -
              greedyStepSurvival r p m * expectedGreedyStep r p) := hsum_id
        _ ≤ (m : ℝ) := by linarith only [htail_le]
  simpa only [Nat.cast_sub hn, Nat.cast_one] using hgen (n - 1)

/-- **Equation `(\ref{XK})`** (`L547–549`): for `2 ≤ r`, `0 < p`, and `1 ≤ n`,
`(n - 1 : ℝ) / expectedGreedyStep r p - 1 < 𝔼[K] ≤ (n - 1 : ℝ) / expectedGreedyStep r p`. -/
theorem integral_greedyCountFrom_bounds {r n : ℕ} (hr : 2 ≤ r) {p : I} (hp : 0 < (p : ℝ))
    (hn : 1 ≤ n) :
    (n - 1 : ℝ) / expectedGreedyStep r p - 1 <
        ∫ ω, (greedyCountFrom r ω 1 (n - 1) : ℝ) ∂hypergraphMeasure r ℕ+ p ∧
      ∫ ω, (greedyCountFrom r ω 1 (n - 1) : ℝ) ∂hypergraphMeasure r ℕ+ p ≤
        (n - 1 : ℝ) / expectedGreedyStep r p := by
  have hex_pos : 0 < expectedGreedyStep r p := by
    obtain ⟨c₁, _, hc₁, _, hbd⟩ := exists_const_le_expectedGreedyStep_le hr
    exact lt_of_lt_of_le (div_pos hc₁ (Real.rpow_pos_of_pos hp _)) (hbd p hp).1
  refine ⟨?_, ?_⟩
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hex_pos]; exact wald_greedyCountFrom_lt hr hp hn
  · rw [le_div_iff₀ hex_pos]; exact wald_greedyCountFrom_le hr hp hn

/-- **Expected lower bound from GREEDY** (`L547–551`):
for `2 ≤ r`, `0 < p`, and `1 ≤ n`,
`(n - 1 : ℝ) / expectedGreedyStep r p - 1 ≤ 𝔼[maxOrderedLoosePathLength H]` in `H^{(r)}(n, p)`. -/
theorem sub_one_div_expectedGreedyStep_le_integral_maxOrderedLoosePathLength {r n : ℕ}
    (hr : 2 ≤ r) {p : I} (hp : 0 < (p : ℝ)) (hn : 1 ≤ n) :
    (n - 1 : ℝ) / expectedGreedyStep r p - 1 ≤
      ∫ ω, (maxOrderedLoosePathLength (fromEdgeConfig ω) : ℝ) ∂hypergraphMeasure r (Fin n) p := by
  have hdiv := (integral_greedyCountFrom_bounds hr hp hn).1
  have hmp := measurePreserving_restrictFin (r := r) n p
  have h1_int : Integrable (fun ω : EdgeConfig r ℕ+ ↦
      (greedyCountFrom r ω 1 (n - 1) : ℝ)) (hypergraphMeasure r ℕ+ p) :=
    (integrable_const ((n - 1 : ℕ) : ℝ)).mono'
      (measurable_greedyCountFrom hr (n - 1)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast greedyCountFrom_le r ω (n - 1) 1)
  have h2_int : Integrable (fun ω : EdgeConfig r ℕ+ ↦
      (maxOrderedLoosePathLength (fromEdgeConfig (restrictFin n ω)) : ℝ))
      (hypergraphMeasure r ℕ+ p) :=
    hmp.integrable_comp_of_integrable (Integrable.of_finite (f := fun ω' : EdgeConfig r (Fin n) ↦
      (maxOrderedLoosePathLength (fromEdgeConfig ω') : ℝ)))
  have hle_int := integral_mono h1_int h2_int fun ω ↦
    Nat.cast_le.mpr (greedyCountFrom_le_maxOrderedLoosePathLength hr hn ω)
  have hcomp :
      ∫ ω, (maxOrderedLoosePathLength (fromEdgeConfig (restrictFin n ω)) : ℝ)
          ∂hypergraphMeasure r ℕ+ p =
        ∫ ω, (maxOrderedLoosePathLength (fromEdgeConfig ω) : ℝ)
          ∂hypergraphMeasure r (Fin n) p := by
    rw [← hmp.map_eq]
    exact (integral_map hmp.measurable.aemeasurable
      (f := fun ω' : EdgeConfig r (Fin n) ↦
        (maxOrderedLoosePathLength (fromEdgeConfig ω') : ℝ))
      (measurable_from_top.comp measurable_maxOrderedLoosePathLength).aestronglyMeasurable).symm
  exact (hdiv.trans_le (hle_int.trans_eq hcomp)).le

end GreedyWald

end Papers.arxiv_2504_12196
