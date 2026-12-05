module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Akitaya, Matias Korman, Frederick
   Stock, "Input-Sensitive Reconfiguration of Sliding Cubes", arXiv:2507.04170,
   https://arxiv.org/abs/2507.04170. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04170.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Push

/-!
# Soundness of the Quasi-Compact Slide-Down Phase (Algorithm 1, Lines 335–337)

This module proves that the post-loop downward-sliding phase of Algorithm 1 (`Compactify`,
`main.tex:335-337, 646-648`) is unconditionally sound: every
downward slide of a `z > 0` module into an empty cell below it preserves connectivity,
origin-corner placement, quasi-compactness above `z = 0`, and bounding-box containment,
terminating with every module at `z > 0` compact.

## Main results

* `quasiCompact_slideDown_step`: single-step validity and invariant preservation.
* `quasiCompact_slideDown_sound`: termination with every `z > 0` module compact in at most
  `totalL1Norm C` moves inside `InPlaceTrace C C' 0`.
-/

public section

namespace Papers.arxiv_2507_04170

/-! ### Private Graph-Separation and Trace Helpers -/

private abbrev AdjIn (D : Config) (x y : Cell) : Prop :=
  x ∈ D ∧ y ∈ D ∧ Adjacent x y

private theorem adjIn_symm {D : Config} {a b : Cell}
    (h : Relation.ReflTransGen (AdjIn D) a b) : Relation.ReflTransGen (AdjIn D) b a := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, hstep.2.2.symm⟩ ih

private theorem adjIn_mono {D₁ D₂ : Config} (hsub : D₁ ⊆ D₂) {a b : Cell}
    (h : Relation.ReflTransGen (AdjIn D₁) a b) : Relation.ReflTransGen (AdjIn D₂) a b := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail ⟨hsub hstep.1, hsub hstep.2.1, hstep.2.2⟩

private theorem not_isConnected_of_cut {D : Config} (P : Cell → Prop) {v w : Cell}
    (hv : v ∈ D) (hw : w ∈ D) (hPv : P v) (hPw : ¬ P w)
    (hcut : ∀ a ∈ D, ∀ b ∈ D, Adjacent a b → P a → P b) : ¬ IsConnected D := by
  intro hconn
  have hreach := ((isConnected_iff D).mp hconn).2 v hv w hw
  have hpres : ∀ a b, Relation.ReflTransGen (AdjIn D) a b → P a → P b := by
    intro a b hab
    induction hab with
    | refl => exact id
    | tail _ hstep ih => exact fun hPa ↦ hcut _ hstep.1 _ hstep.2.1 hstep.2.2 (ih hPa)
  exact hPw (hpres v w hreach hPv)

private theorem adj_dx {x y z : ℤ} : Adjacent (x, y, z) (x + 1, y, z) := by
  simpa using adjacent_step .posX (x, y, z)

private theorem adj_dy {x y z : ℤ} : Adjacent (x, y, z) (x, y + 1, z) := by
  simpa using adjacent_step .posY (x, y, z)

private theorem adj_dz {x y z : ℤ} : Adjacent (x, y, z) (x, y, z + 1) := by
  simpa using adjacent_step .posZ (x, y, z)

private theorem adjacent_coord_cases {a b : Cell} (h : Adjacent a b) :
    (b = (a.1 + 1, a.2.1, a.2.2)) ∨ (b = (a.1 - 1, a.2.1, a.2.2)) ∨
    (b = (a.1, a.2.1 + 1, a.2.2)) ∨ (b = (a.1, a.2.1 - 1, a.2.2)) ∨
    (b = (a.1, a.2.1, a.2.2 + 1)) ∨ (b = (a.1, a.2.1, a.2.2 - 1)) := by
  obtain ⟨d, rfl⟩ := (adjacent_iff_exists_dir a b).mp h
  cases d <;> simp

/-! ### Section 1: Soundness of the Quasi-Compact Slide-Down Phase (`Algorithm 1` lines 335–337) -/

/-- One iteration of the slide-down loop in Algorithm 1 (`main.tex:335-337, 646-648`): if `C` is
connected, has origin corner, and every module at `z > 0` is quasi-compact, then any module
`m ∈ C` with `z > 0` and empty lower neighbor `(m.1, m.2.1, m.2.2 - 1)` executes a valid downward
slide preserving all invariants and strictly decreasing `totalL1Norm` by `1`. -/
theorem quasiCompact_slideDown_step {C : Config} (hC : IsConnected C)
    (horig : HasOriginCorner C)
    (hqc : ∀ w ∈ C, 0 < w.2.2 → IsQuasiCompactCell C w)
    {m : Cell} (hm : m ∈ C) (hmz : 0 < m.2.2)
    (hdown : (m.1, m.2.1, m.2.2 - 1) ∉ C) :
    let m' : Cell := (m.1, m.2.1, m.2.2 - 1)
    let C' : Config := insert m' (C.erase m)
    IsSlide C m m' ∧ IsConnected C' ∧ HasOriginCorner C' ∧
      (∀ w ∈ C', 0 < w.2.2 → IsQuasiCompactCell C' w) ∧
      totalL1Norm C' + 1 = totalL1Norm C ∧
      ∀ c ∈ C', InBBox C c := by
  intro m' C'
  obtain ⟨hpos, ⟨cx0, hcx0, hcx0_eq⟩, ⟨cy0, hcy0, hcy0_eq⟩, ⟨cz0, hcz0, hcz0_eq⟩⟩ :=
    (hasOriginCorner_iff C).mp horig
  obtain ⟨hmx, hmy, _⟩ := (isPositiveOrthant_iff C).mp hpos m hm
  have hdom_not_below : ∀ w ∈ C, 0 < w.2.2 →
      Dominates w m' → ¬ IsBelow m' w → False := by
    intro w hw hwz hdom hnb
    exact hdown ((isQuasiCompactCell_iff C w).mp (hqc w hw hwz) m' hdom hnb)
  -- `m` cannot lie on the `z`-axis `(0, 0, z)`, otherwise its upper column disconnects from `cz0`.
  have hxy_pos : 0 < m.1 ∨ 0 < m.2.1 := by
    by_contra hnot
    have hmx0 : m.1 = 0 := by omega
    have hmy0 : m.2.1 = 0 := by omega
    have hcut : ∀ a ∈ C, ∀ b ∈ C, Adjacent a b →
        (a.1 = 0 ∧ a.2.1 = 0 ∧ m.2.2 ≤ a.2.2) →
        (b.1 = 0 ∧ b.2.1 = 0 ∧ m.2.2 ≤ b.2.2) := by
      intro a ha b hb hadj ⟨hax, hay, haz⟩
      obtain ⟨hbx, hby, hbz⟩ := (isPositiveOrthant_iff C).mp hpos b hb
      rcases adjacent_coord_cases hadj with h | h | h | h | h | h
      · -- `b = (1, 0, a.2.2)` contradicts quasi-compactness of `b` at `m' = (0, 0, m.2.2 - 1)`.
        have hb1 : b.1 = 1 ∧ b.2.1 = 0 ∧ b.2.2 = a.2.2 := by
          rw [h]; dsimp only; exact ⟨by omega, by omega, rfl⟩
        exfalso
        refine hdom_not_below b hb (by omega) ?_ ?_
        · rw [dominates_iff_of_nonneg hbx hby hbz]; dsimp only [m']; omega
        · rw [isBelow_iff]; dsimp only [m']; omega
      · rw [h] at hbx; dsimp only at hbx; omega
      · have hb1 : b.1 = 0 ∧ b.2.1 = 1 ∧ b.2.2 = a.2.2 := by
          rw [h]; dsimp only; exact ⟨by omega, by omega, rfl⟩
        exfalso
        refine hdom_not_below b hb (by omega) ?_ ?_
        · rw [dominates_iff_of_nonneg hbx hby hbz]; dsimp only [m']; omega
        · rw [isBelow_iff]; dsimp only [m']; omega
      · rw [h] at hby; dsimp only at hby; omega
      · rw [h]; dsimp only; exact ⟨by omega, by omega, by omega⟩
      · have hbz_eq : b.2.2 = a.2.2 - 1 := by rw [h]
        have hbx0 : b.1 = 0 := by rw [h]; dsimp only; omega
        have hby0 : b.2.1 = 0 := by rw [h]; dsimp only; omega
        by_cases hgt : m.2.2 < a.2.2
        · exact ⟨hbx0, hby0, by omega⟩
        · have hb_eq : b = m' := by
            ext <;> dsimp only [m'] <;> omega
          rw [hb_eq] at hb
          exact False.elim (hdown hb)
    exact not_isConnected_of_cut (fun c ↦ c.1 = 0 ∧ c.2.1 = 0 ∧ m.2.2 ≤ c.2.2)
      hm hcz0 ⟨hmx0, hmy0, le_rfl⟩ (by omega) hcut hC
  -- `+x` and `+y` neighbors of `m` must be empty.
  have hno_px : (m.1 + 1, m.2.1, m.2.2) ∉ C := by
    intro hmem
    refine hdom_not_below _ hmem hmz ?_ ?_
    · rw [dominates_iff]; dsimp only [m']; omega
    · rw [isBelow_iff]; dsimp only [m']; omega
  have hno_py : (m.1, m.2.1 + 1, m.2.2) ∉ C := by
    intro hmem
    refine hdom_not_below _ hmem hmz ?_ ?_
    · rw [dominates_iff]; dsimp only [m']; omega
    · rw [isBelow_iff]; dsimp only [m']; omega
  -- Helper: cells dominated by `m` and not below `m` are in `C.erase m`.
  have hm_qc := (isQuasiCompactCell_iff C m).mp (hqc m hm hmz)
  have hmem_er_of_dom : ∀ c : Cell, Dominates m c → ¬ IsBelow c m → c ≠ m → c ∈ C.erase m :=
    fun c hdom hnb hne ↦ Finset.mem_erase.mpr ⟨hne, hm_qc c hdom hnb⟩
  -- Pick anchor `a'` among `(-x)` or `(-y)` neighbor of `m` (and `b' = a' - z`).
  have hback : ∃ d : Dir, (d = .negX ∨ d = .negY) ∧
      d.step m ∈ C.erase m ∧ Dir.negZ.step (d.step m) ∈ C.erase m := by
    rcases hxy_pos with hxp | hyp
    · refine ⟨.negX, Or.inl rfl, ?_, ?_⟩
      · refine hmem_er_of_dom _ ?_ ?_ (Dir.step_ne_self .negX m)
        · rw [dominates_iff_of_nonneg hmx hmy (by omega)]; simp; omega
        · rw [isBelow_iff]; simp
      · refine hmem_er_of_dom _ ?_ ?_ (by simp [Prod.ext_iff])
        · rw [dominates_iff_of_nonneg hmx hmy (by omega)]; simp; omega
        · rw [isBelow_iff]; simp
    · refine ⟨.negY, Or.inr rfl, ?_, ?_⟩
      · refine hmem_er_of_dom _ ?_ ?_ (Dir.step_ne_self .negY m)
        · rw [dominates_iff_of_nonneg hmx hmy (by omega)]; simp; omega
        · rw [isBelow_iff]; simp
      · refine hmem_er_of_dom _ ?_ ?_ (by simp [Prod.ext_iff])
        · rw [dominates_iff_of_nonneg hmx hmy (by omega)]; simp; omega
        · rw [isBelow_iff]; simp
  obtain ⟨d₀, hd₀, ha'er, hb'er⟩ := hback
  -- Show every neighbor of `m` in `C.erase m` reaches `a' := d₀.step m` inside `C.erase m`.
  have hconn_er : IsConnected (C.erase m) := by
    refine hC.erase_of_neighbors_connected ⟨d₀.step m, ha'er⟩ fun u hu v hv hmu hmv ↦ ?_
    have to_a' : ∀ w ∈ C.erase m, Adjacent m w →
        Relation.ReflTransGen (AdjIn (C.erase m)) w (d₀.step m) := by
      intro w hw hadj
      have hwC : w ∈ C := Finset.mem_of_mem_erase hw
      rcases adjacent_coord_cases hadj with h | h | h | h | h | h
      · exact absurd (h ▸ hwC) hno_px
      · -- `w = (m.1 - 1, m.2.1, m.2.2)`
        rcases hd₀ with rfl | rfl
        · have heq : w = Dir.negX.step m := by rw [h]; simp
          exact heq ▸ .refl
        · have hxp : 0 < m.1 := by
            have := ((isPositiveOrthant_iff C).mp hpos w hwC).1; rw [h] at this; omega
          have hyp : 0 < m.2.1 := by
            have := ((isPositiveOrthant_iff C).mp hpos _ (Finset.mem_of_mem_erase ha'er)).2.1
            simp at this; omega
          set c := (m.1 - 1, m.2.1 - 1, m.2.2)
          have hc : c ∈ C.erase m := hmem_er_of_dom c
            (by rw [dominates_iff_of_nonneg hmx hmy (by omega)]; dsimp only [c]; omega)
            (by rw [isBelow_iff]; dsimp only [c]; omega)
            (by simp [c, Prod.ext_iff])
          have hwc : Adjacent w c := by
            rw [h]; simpa [c] using adjacent_step .negY (m.1 - 1, m.2.1, m.2.2)
          have hca : Adjacent c (Dir.negY.step m) := by
            simpa [c] using (adjacent_step .negX (m.1, m.2.1 - 1, m.2.2)).symm
          exact (Relation.ReflTransGen.single ⟨hw, hc, hwc⟩).tail ⟨hc, ha'er, hca⟩
      · exact absurd (h ▸ hwC) hno_py
      · -- `w = (m.1, m.2.1 - 1, m.2.2)`
        rcases hd₀ with rfl | rfl
        · have hyp : 0 < m.2.1 := by
            have := ((isPositiveOrthant_iff C).mp hpos w hwC).2.1
            rw [h] at this; dsimp only at this; omega
          have hxp : 0 < m.1 := by
            have := ((isPositiveOrthant_iff C).mp hpos _ (Finset.mem_of_mem_erase ha'er)).1
            simp at this; omega
          set c := (m.1 - 1, m.2.1 - 1, m.2.2)
          have hc : c ∈ C.erase m := hmem_er_of_dom c
            (by rw [dominates_iff_of_nonneg hmx hmy (by omega)]; dsimp only [c]; omega)
            (by rw [isBelow_iff]; dsimp only [c]; omega)
            (by simp [c, Prod.ext_iff])
          have hwc : Adjacent w c := by
            rw [h]; simpa [c] using adjacent_step .negX (m.1, m.2.1 - 1, m.2.2)
          have hca : Adjacent c (Dir.negX.step m) := by
            simpa [c] using (adjacent_step .negY (m.1 - 1, m.2.1, m.2.2)).symm
          exact (Relation.ReflTransGen.single ⟨hw, hc, hwc⟩).tail ⟨hc, ha'er, hca⟩
        · have heq : w = Dir.negY.step m := by rw [h]; simp
          exact heq ▸ .refl
      · -- `w = (m.1, m.2.1, m.2.2 + 1)`: quasi-compact gives `d₀.step w ∈ C.erase m`.
        have hwz : 0 < w.2.2 := by rw [h]; dsimp only; omega
        have hw_qc := (isQuasiCompactCell_iff C w).mp (hqc w hwC hwz)
        have hdw_mem : d₀.step w ∈ C := by
          apply hw_qc
          · rcases hd₀ with rfl | rfl
            · have hxp : 0 < m.1 := by
                have := ((isPositiveOrthant_iff C).mp hpos _ (Finset.mem_of_mem_erase ha'er)).1
                simp at this; omega
              rw [dominates_iff_of_nonneg (by rw [h]; omega) (by rw [h]; omega) (by omega)]
              rw [h]; simp; omega
            · have hyp : 0 < m.2.1 := by
                have := ((isPositiveOrthant_iff C).mp hpos _ (Finset.mem_of_mem_erase ha'er)).2.1
                simp at this; omega
              rw [dominates_iff_of_nonneg (by rw [h]; omega) (by rw [h]; omega) (by omega)]
              rw [h]; simp; omega
          · rw [isBelow_iff]
            rcases hd₀ with rfl | rfl <;> simp
        have hdw_ne : d₀.step w ≠ m := by
          rcases hd₀ with rfl | rfl <;> rw [h] <;> simp [Prod.ext_iff]
        have hdw_er : d₀.step w ∈ C.erase m := Finset.mem_erase.mpr ⟨hdw_ne, hdw_mem⟩
        have hdw_adj : Adjacent (d₀.step w) (d₀.step m) := by
          rw [h]
          rcases hd₀ with rfl | rfl
          · simpa using (adjacent_step .posZ (m.1 - 1, m.2.1, m.2.2)).symm
          · simpa using (adjacent_step .posZ (m.1, m.2.1 - 1, m.2.2)).symm
        exact (Relation.ReflTransGen.single ⟨hw, hdw_er, adjacent_step d₀ w⟩).tail
          ⟨hdw_er, ha'er, hdw_adj⟩
      · exact absurd (h ▸ hwC) hdown
    exact (to_a' u hu hmu).trans (adjIn_symm (to_a' v hv hmv))
  have hslide : IsSlide C m m' := by
    rw [isSlide_iff_dir]
    refine ⟨hm, hdown, hconn_er, .negZ, d₀, ?_, by simp [m'],
      Finset.mem_of_mem_erase ha'er, Finset.mem_of_mem_erase hb'er⟩
    rcases hd₀ with rfl | rfl <;> simp [Dir.perp_iff]
  have hC'_conn : IsConnected C' := (ValidMove.of_slide hslide).isConnected_target
  have hpos' : IsPositiveOrthant C' := by
    rw [isPositiveOrthant_iff]
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hcer
    · dsimp only [m']; omega
    · exact (isPositiveOrthant_iff C).mp hpos c (Finset.mem_of_mem_erase hcer)
  have horig' : HasOriginCorner C' := by
    rw [hasOriginCorner_iff]
    refine ⟨hpos', ?_, ?_, ?_⟩
    · by_cases h : cx0 = m
      · exact ⟨m', Finset.mem_insert_self _ _, by rw [h] at hcx0_eq; dsimp only [m']; omega⟩
      · exact ⟨cx0, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h, hcx0⟩), hcx0_eq⟩
    · by_cases h : cy0 = m
      · exact ⟨m', Finset.mem_insert_self _ _, by rw [h] at hcy0_eq; dsimp only [m']; omega⟩
      · exact ⟨cy0, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h, hcy0⟩), hcy0_eq⟩
    · have hcz_ne : cz0 ≠ m := by intro heq; rw [heq] at hcz0_eq; omega
      exact ⟨cz0, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hcz_ne, hcz0⟩), hcz0_eq⟩
  have hqc' : ∀ w ∈ C', 0 < w.2.2 → IsQuasiCompactCell C' w := by
    intro w hw hwz
    rw [isQuasiCompactCell_iff]
    intro c hdom hnb
    rcases Finset.mem_insert.mp hw with rfl | hwer
    · -- `w = m'`: `c` is dominated by `m`, not below `m`, and `c ≠ m` (since `c.2.2 ≤ m.2.2 - 1`).
      by_cases hceq : c = m'
      · exact hceq ▸ Finset.mem_insert_self _ _
      · have hcm_dom : Dominates m c :=
          dominates_trans
            (by rw [dominates_iff_of_nonneg hmx hmy (by omega)]; dsimp only [m']; omega) hdom
        have hcz_le : c.2.2 ≤ m.2.2 - 1 := by
          rw [dominates_iff_of_nonneg (by dsimp only [m']; omega) (by dsimp only [m']; omega)
            (by dsimp only [m']; omega)] at hdom
          dsimp only [m'] at hdom; omega
        have hcm_nb : ¬ IsBelow c m := by
          intro hbel
          rw [isBelow_iff] at hbel
          have hlt : c.2.2 < m.2.2 - 1 := by
            by_contra hge
            exact hceq (by ext <;> dsimp only [m'] <;> omega)
          exact hnb (by rw [isBelow_iff]; dsimp only [m']; omega)
        exact Finset.mem_insert_of_mem
          (hmem_er_of_dom c hcm_dom hcm_nb (by intro h; rw [h] at hcz_le; omega))
    · have hwC : w ∈ C := Finset.mem_of_mem_erase hwer
      have hwm : w ≠ m := (Finset.mem_erase.mp hwer).1
      have hcC : c ∈ C := (isQuasiCompactCell_iff C w).mp (hqc w hwC hwz) c hdom hnb
      by_cases hcm : c = m
      · subst hcm
        -- `w` dominates `m` and `m` is not below `w`, so `w` also dominates `m'` not below `w`.
        obtain ⟨hwx, hwy, _⟩ := (isPositiveOrthant_iff C).mp hpos w hwC
        rw [dominates_iff_of_nonneg hwx hwy (by omega)] at hdom
        rw [isBelow_iff] at hnb
        exfalso
        refine hdom_not_below w hwC hwz ?_ ?_
        · rw [dominates_iff_of_nonneg hwx hwy (by omega)]; dsimp only [m']; omega
        · rw [isBelow_iff]; dsimp only [m']
          rintro ⟨h1, h2, _⟩
          by_cases h3 : c.2.2 < w.2.2
          · exact hnb ⟨h1, h2, h3⟩
          · exact hwm (by ext <;> omega)
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hcm, hcC⟩)
  have hnorm : totalL1Norm C' + 1 = totalL1Norm C := by
    have hm'_not_er : m' ∉ C.erase m := fun h ↦ hdown (Finset.mem_of_mem_erase h)
    rw [totalL1Norm_eq_sum, totalL1Norm_eq_sum, Finset.sum_insert hm'_not_er]
    have hadd := Finset.add_sum_erase C l1Norm hm
    have hl1 : l1Norm m' + 1 = l1Norm m := by
      simp only [l1Norm_eq_sum, m']
      omega
    rw [← hadd]
    omega
  have hbbox : ∀ c ∈ C', InBBox C c := by
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hcer
    · rw [inBBox_iff]
      exact ⟨⟨m, hm, le_rfl⟩, ⟨m, hm, le_rfl⟩, ⟨m, hm, le_rfl⟩, ⟨m, hm, le_rfl⟩,
        ⟨cz0, hcz0, by dsimp only [m']; omega⟩, ⟨m, hm, by dsimp only [m']; omega⟩⟩
    · exact mem_inBBox (Finset.mem_of_mem_erase hcer)
  exact ⟨hslide, hC'_conn, horig', hqc', hnorm, hbbox⟩

/-- **Soundness of Algorithm 1 lines 335–337 (`main.tex:335-337, 646-648`)**:
Iterating downward slides on any connected `HasOriginCorner` configuration whose `z > 0` modules
are quasi-compact yields a configuration where every `z > 0` module is **compact**, via an
in-place valid trace (`InPlaceTrace C C' 0`) of at most `totalL1Norm C` moves. -/
theorem quasiCompact_slideDown_sound {C : Config} (hC : IsConnected C)
    (horig : HasOriginCorner C)
    (hqc : ∀ w ∈ C, 0 < w.2.2 → IsQuasiCompactCell C w) :
    ∃ (C' : Config) (trace : List Config),
      IsValidTrace trace ∧ trace.head? = some C ∧ trace.getLast? = some C' ∧
      traceMoves trace ≤ totalL1Norm C ∧ InPlaceTrace C C' 0 trace ∧
      IsConnected C' ∧ HasOriginCorner C' ∧
      ∀ w ∈ C', 0 < w.2.2 → IsCompactCell C' w := by
  suffices hgen : ∀ (N : ℕ) (X : Config), totalL1Norm X ≤ N → IsConnected X →
      HasOriginCorner X → (∀ w ∈ X, 0 < w.2.2 → IsQuasiCompactCell X w) →
      ∃ (X' : Config) (trace : List Config),
        IsValidTrace trace ∧ trace.head? = some X ∧ trace.getLast? = some X' ∧
        traceMoves trace ≤ totalL1Norm X ∧
        (∀ Y ∈ trace, ∀ c ∈ Y, InBBox X c) ∧
        IsConnected X' ∧ HasOriginCorner X' ∧
        ∀ w ∈ X', 0 < w.2.2 → IsCompactCell X' w by
    obtain ⟨C', trace, hval, hhead, hlast, hmv, hbb, hC', horig', hcomp⟩ :=
      hgen (totalL1Norm C) C le_rfl hC horig hqc
    refine ⟨C', trace, hval, hhead, hlast, hmv,
      inPlaceTrace_zero_of_inBBox (fun Y hY c hc ↦ (hbb Y hY c hc).mono Finset.subset_union_left),
      hC', horig', hcomp⟩
  intro N
  induction N with
  | zero =>
    intro X hN hX hXo hXqc
    refine ⟨X, [X], isValidTrace_singleton X, rfl, rfl, by simp, fun Y hY c hc ↦ ?_,
      hX, hXo, fun w hw hwz ↦ ?_⟩
    · rw [List.mem_singleton.mp hY] at hc; exact mem_inBBox hc
    · exfalso
      have hle := Finset.single_le_sum (f := l1Norm) (fun _ _ ↦ Nat.zero_le _) hw
      rw [← totalL1Norm_eq_sum] at hle
      have : 0 < l1Norm w := by rw [l1Norm_eq_sum]; omega
      omega
  | succ N ih =>
    intro X hN hX hXo hXqc
    classical
    by_cases hex : ∃ m ∈ X, 0 < m.2.2 ∧ (m.1, m.2.1, m.2.2 - 1) ∉ X
    · obtain ⟨m, hm, hmz, hdown⟩ := hex
      obtain ⟨hslide, hX₁, hX₁o, hX₁qc, hnorm, hbb₁⟩ :=
        quasiCompact_slideDown_step hX hXo hXqc hm hmz hdown
      set X₁ : Config := insert (m.1, m.2.1, m.2.2 - 1) (X.erase m)
      obtain ⟨X', t', ht'_val, ht'_head, ht'_last, ht'_mv, ht'_bb, hX', hX'o, hX'comp⟩ :=
        ih X₁ (by omega) hX₁ hX₁o hX₁qc
      cases ht' : t' with
      | nil => exact absurd ht' ht'_val.nonempty
      | cons a rest =>
        rw [ht', List.head?_cons, Option.some.injEq] at ht'_head
        subst ht'_head
        refine ⟨X', X :: X₁ :: rest,
          isValidTrace_cons_cons.mpr ⟨ValidMove.of_slide hslide, ht' ▸ ht'_val⟩,
          rfl, by simpa [ht'] using ht'_last,
          by simp only [traceMoves_cons_cons]; rw [ht'] at ht'_mv; omega,
          fun Y hY c hc ↦ ?_, hX', hX'o, hX'comp⟩
        rcases List.mem_cons.mp hY with rfl | hY'
        · exact mem_inBBox hc
        · have hc₁ : InBBox X₁ c := ht'_bb Y (ht' ▸ hY') c hc
          rw [inBBox_iff] at hc₁ ⊢
          rcases hc₁ with ⟨⟨a1, ha1, h1⟩, ⟨b1, hb1, h2⟩, ⟨a2, ha2, h3⟩, ⟨b2, hb2, h4⟩,
            ⟨a3, ha3, h5⟩, ⟨b3, hb3, h6⟩⟩
          obtain ⟨⟨x1, hx1, hx1'⟩, _⟩ := (inBBox_iff X a1).mp (hbb₁ a1 ha1)
          obtain ⟨_, ⟨x2, hx2, hx2'⟩, _⟩ := (inBBox_iff X b1).mp (hbb₁ b1 hb1)
          obtain ⟨_, _, ⟨y1, hy1, hy1'⟩, _⟩ := (inBBox_iff X a2).mp (hbb₁ a2 ha2)
          obtain ⟨_, _, _, ⟨y2, hy2, hy2'⟩, _⟩ := (inBBox_iff X b2).mp (hbb₁ b2 hb2)
          obtain ⟨_, _, _, _, ⟨z1, hz1, hz1'⟩, _⟩ := (inBBox_iff X a3).mp (hbb₁ a3 ha3)
          obtain ⟨_, _, _, _, _, ⟨z2, hz2, hz2'⟩⟩ := (inBBox_iff X b3).mp (hbb₁ b3 hb3)
          exact ⟨⟨x1, hx1, by omega⟩, ⟨x2, hx2, by omega⟩, ⟨y1, hy1, by omega⟩,
            ⟨y2, hy2, by omega⟩, ⟨z1, hz1, by omega⟩, ⟨z2, hz2, by omega⟩⟩
    · -- No `z > 0` module has an empty lower neighbor, so every `z > 0` module is compact.
      push Not at hex
      refine ⟨X, [X], isValidTrace_singleton X, rfl, rfl, by simp, fun Y hY c hc ↦ ?_,
        hX, hXo, fun w hw hwz ↦ ?_⟩
      · rw [List.mem_singleton.mp hY] at hc; exact mem_inBBox hc
      · rw [isCompactCell_iff]
        intro c hdom
        by_cases hbel : IsBelow c w
        · obtain ⟨hcx, hcy, hcz_lt⟩ := (isBelow_iff c w).mp hbel
          obtain ⟨hpos, _⟩ := (hasOriginCorner_iff X).mp hXo
          obtain ⟨hwx, hwy, _⟩ := (isPositiveOrthant_iff X).mp hpos w hw
          have hcz_nn : 0 ≤ c.2.2 := by
            rw [dominates_iff_of_nonneg hwx hwy (by omega)] at hdom; omega
          -- Step downward from `w.2.2` to `c.2.2` using `hex`.
          have hdown_all : ∀ k : ℕ, (k : ℤ) ≤ w.2.2 → (w.1, w.2.1, w.2.2 - k) ∈ X := by
            intro k
            induction k with
            | zero => intro _; simpa using hw
            | succ k ihk =>
              intro hk
              have hprev : (w.1, w.2.1, w.2.2 - k) ∈ X := ihk (by omega)
              have hstep := hex _ hprev (by dsimp only; omega)
              have heq : w.2.2 - (k : ℤ) - 1 = w.2.2 - ((k + 1 : ℕ) : ℤ) := by omega
              rwa [heq] at hstep
          have hmem := hdown_all (w.2.2 - c.2.2).toNat (by omega)
          have heq : (w.1, w.2.1, w.2.2 - ((w.2.2 - c.2.2).toNat : ℤ)) = c := by
            ext <;> dsimp only <;> omega
          rwa [heq] at hmem
        · exact (isQuasiCompactCell_iff X w).mp (hXqc w hw hwz) c hdom hbel

/-- Concrete non-degenerate witness for `quasiCompact_slideDown_sound`: on
`C = {(0, 0, 0), (0, 0, 1), (1, 0, 1)}`, every `z > 0` module is quasi-compact while `(1, 0, 1)`
is not compact (`(1, 0, 0) ∉ C`). -/
theorem quasiCompact_slideDown_witness :
    let C : Config := {(0, 0, 0), (0, 0, 1), (1, 0, 1)}
    IsConnected C ∧ HasOriginCorner C ∧
    (∀ w ∈ C, 0 < w.2.2 → IsQuasiCompactCell C w) ∧
    ¬ IsCompactCell C (1, 0, 1) ∧
    ∃ (C' : Config) (trace : List Config),
      IsValidTrace trace ∧ trace.head? = some C ∧ trace.getLast? = some C' ∧
      traceMoves trace ≤ totalL1Norm C ∧ InPlaceTrace C C' 0 trace ∧
      IsConnected C' ∧ HasOriginCorner C' ∧
      ∀ w ∈ C', 0 < w.2.2 → IsCompactCell C' w := by
  intro C
  have hconn : IsConnected C := by
    have h0 := isConnected_singleton ((0 : ℤ), (0 : ℤ), (0 : ℤ))
    have h1 := h0.insert_of_adj (a := (0, 0, 0)) (b := (0, 0, 1)) (by simp)
      (by simpa using adjacent_step .posZ (0, 0, 0))
    have h2 := h1.insert_of_adj (a := (0, 0, 1)) (b := (1, 0, 1)) (by simp)
      (by simpa using adjacent_step .posX (0, 0, 1))
    have heq : C = {(1, 0, 1), (0, 0, 1), (0, 0, 0)} := by decide
    exact heq ▸ h2
  have horig : HasOriginCorner C := by
    rw [hasOriginCorner_iff, isPositiveOrthant_iff]
    refine ⟨?_, ⟨(0, 0, 0), by decide, rfl⟩, ⟨(0, 0, 0), by decide, rfl⟩,
      ⟨(0, 0, 0), by decide, rfl⟩⟩
    intro c hc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩
  have hqc : ∀ w ∈ C, 0 < w.2.2 → IsQuasiCompactCell C w := by
    intro w hw hwz
    rw [isQuasiCompactCell_iff]
    intro c hdom hnb
    rw [isBelow_iff] at hnb
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
    rcases c with ⟨x, y, z⟩
    rcases hw with rfl | rfl | rfl
    · dsimp only at hwz; omega
    · rw [dominates_iff_of_nonneg (by decide) (by decide) (by decide)] at hdom
      dsimp only at hdom hnb
      have : x = 0 ∧ y = 0 ∧ z = 1 := by omega
      rcases this with ⟨rfl, rfl, rfl⟩; exact Or.inr (Or.inl rfl)
    · rw [dominates_iff_of_nonneg (by decide) (by decide) (by decide)] at hdom
      dsimp only at hdom hnb
      have : (x = 0 ∧ y = 0 ∧ z = 0) ∨ (x = 0 ∧ y = 0 ∧ z = 1) ∨ (x = 1 ∧ y = 0 ∧ z = 1) := by
        omega
      rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  have hnc : ¬ IsCompactCell C (1, 0, 1) := by
    intro hcomp
    have hdom : Dominates (1, 0, 1) (1, 0, 0) :=
      (dominates_iff_of_nonneg (by decide) (by decide) (by decide)).mpr (by decide)
    have hmem : (1, 0, 0) ∈ C := (isCompactCell_iff C _).mp hcomp (1, 0, 0) hdom
    revert hmem; decide
  exact ⟨hconn, horig, hqc, hnc, quasiCompact_slideDown_sound hconn horig hqc⟩

end Papers.arxiv_2507_04170
