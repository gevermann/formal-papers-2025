module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lai Jiang, Xiao-Hui Li, Zhen Liang, Huo-Jun
   Ruan, "Box dimension of the graphs of recurrent fractal interpolation functions",
   arXiv:2510.02754, https://arxiv.org/abs/2510.02754. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2510_02754.BasicSets

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Grid Subintervals, Restricted Index Sets, and Structural Equivalences

Formalizes the uniform grid intervals $I_{r,i}^{m+1}$ (`k = m + 1`), child subdivisions, inverse
domains $D_{r,i}^{m+1} = L_n^{-1}(I_{r,i}^{m+1})$, restricted index sets $\Theta_{r,m+1}$ and
$\widetilde{\Theta}_{r,m+1}$, finite difference $B_{r,k} \setminus \bigcup \mathcal{B}_{r,k}$,
Lemma `lem:Theta-simple-facts`, the child-domain transport correspondence, and Lemma
`lem:equivalent-cr`.

## Main declarations

- `Papers.arxiv_2510_02754.GenAffineRFIF.gridCount`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.gridLen`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.gridOwner`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.gridInterval`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.gridChild`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.gridDomain`
- `Papers.arxiv_2510_02754.GenAffineRFIF.gridDomain_succ_eq_cell`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.gridDomain_succ_eq_sub_cell`

## Source correspondence

- `RFIF-JLLR-1002.tex`:
  - Section 2.1 (`L359-L380`, `eq:Iri-def`, `eq:Irt-One`)
  - Section 2.2 (`L386-L388`): `gridDomain` ($D_{r,i}^k$)
  - Section 3.1 (`L496-L573`, `lem:Theta-simple-facts`, `eq:Theta-simple-facts-1`, `eq:3-1`,
    `eq:3-2`, `eq:wdt-relation`, `lem:equivalent-cr`)
-/

public section

namespace Papers.arxiv_2510_02754

open Set

namespace GenAffineRFIF

section GridDefinitions

/-- Number of uniform grid intervals at level `m` ($k = m + 1$): $d_r T_r^m$. -/
@[expose]
noncomputable def gridCount (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ) : ℕ :=
  g.sccCard r * g.period r ^ m

/-- Strict positivity of `g.gridCount r m`. -/
theorem gridCount_pos (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ) :
    0 < g.gridCount r m :=
  Nat.mul_pos (g.sccCard_pos r) (pow_pos (g.period_pos r) m)

instance instNeZeroGridCount (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ) :
    NeZero (g.gridCount r m) :=
  ⟨(g.gridCount_pos r m).ne'⟩

instance instNonemptyFinGridCount (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ) :
    Nonempty (Fin (g.gridCount r m)) :=
  ⟨⟨0, g.gridCount_pos r m⟩⟩

/-- Length $\Delta / T_r^m$ of each grid interval $I_{r, i}^{m+1}$ (`k = m + 1`). -/
noncomputable def gridLen (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ) : ℝ :=
  g.stepLen / (g.period r : ℝ) ^ m

/-- Definitional unfolding of `gridLen`. -/
lemma gridLen_def (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ) :
    g.gridLen r m = g.stepLen / (g.period r : ℝ) ^ m := by
  rfl

/-- Subdivision identity $\Delta = T_r^m \cdot \mathrm{gridLen}(r, m)$. -/
theorem stepLen_eq_pow_mul_gridLen (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ) :
    g.stepLen = (g.period r : ℝ) ^ m * g.gridLen r m := by
  have hpow_ne : (g.period r : ℝ) ^ m ≠ 0 :=
    (pow_pos (Nat.cast_pos.mpr (g.period_pos r)) m).ne'
  rw [gridLen_def, mul_div_cancel₀ _ hpow_ne]

/-- Positivity of `g.gridLen r m`. -/
theorem gridLen_pos (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ) : 0 < g.gridLen r m :=
  div_pos g.stepLen_pos (pow_pos (Nat.cast_pos.mpr (g.period_pos r)) m)

/-- Subdivision relation `gridLen r (m + 1) = gridLen r m / T_r`. -/
theorem gridLen_succ (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ) :
    g.gridLen r (m + 1) = g.gridLen r m / (g.period r : ℝ) := by
  simp only [gridLen, pow_succ, div_div]

/-- At `m = 0`, `gridLen r 0 = g.stepLen`. -/
theorem gridLen_zero (g : GenAffineRFIF) (r : Fin g.sccCount) :
    g.gridLen r 0 = g.stepLen := by
  simp [gridLen]

/-- Product-to-grid index equivalence `Fin d_r × Fin (T_r^m) ≃ Fin (d_r T_r^m)`. -/
noncomputable def gridIndexEquiv (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ) :
    Fin (g.sccCard r) × Fin (g.period r ^ m) ≃ Fin (g.gridCount r m) :=
  finProdFinEquiv

/-- The unique SCC subinterval index $a_{r, t} \in \Lambda_r$ owning `i : Fin (g.gridCount r m)`. -/
noncomputable def gridOwner (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i : Fin (g.gridCount r m)) : Fin g.N :=
  g.sccElem r ((g.gridIndexEquiv r m).symm i).1

/-- Local grid offset $j \in \{0, \dots, T_r^m - 1\}$ inside $I_{\mathrm{gridOwner}(i)}$. -/
noncomputable def gridOffset (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i : Fin (g.gridCount r m)) : ℕ :=
  ((g.gridIndexEquiv r m).symm i).2.1

/-- `gridOwner` evaluated on `gridIndexEquiv r m (t, j)`. -/
@[simp]
theorem gridOwner_gridIndexEquiv (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (t : Fin (g.sccCard r)) (j : Fin (g.period r ^ m)) :
    g.gridOwner r m (g.gridIndexEquiv r m (t, j)) = g.sccElem r t := by
  simp [gridOwner]

/-- `gridOffset` evaluated on `gridIndexEquiv r m (t, j)`. -/
@[simp]
theorem gridOffset_gridIndexEquiv (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (t : Fin (g.sccCard r)) (j : Fin (g.period r ^ m)) :
    g.gridOffset r m (g.gridIndexEquiv r m (t, j)) = j.1 := by
  simp [gridOffset]

/-- `gridOffset < T_r^m`. -/
theorem gridOffset_lt (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i : Fin (g.gridCount r m)) : g.gridOffset r m i < g.period r ^ m :=
  ((g.gridIndexEquiv r m).symm i).2.isLt

/-- Global integer grid coordinate in $[0, N T_r^m)$ for `i : Fin (g.gridCount r m)`. -/
noncomputable def gridGlobalPos (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i : Fin (g.gridCount r m)) : ℕ :=
  (g.gridOwner r m i).1 * g.period r ^ m + g.gridOffset r m i

/-- Every `gridOwner` belongs to `g.toRFIFData.scc r`. -/
theorem gridOwner_mem_scc (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i : Fin (g.gridCount r m)) : g.gridOwner r m i ∈ g.toRFIFData.scc r :=
  g.sccElem_mem_scc r _

/-- `gridGlobalPos` is injective on `Fin (g.gridCount r m)`. -/
theorem gridGlobalPos_injective (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ) :
    Function.Injective (g.gridGlobalPos r m) := by
  intro i₁ i₂ heq
  dsimp only [gridGlobalPos] at heq
  have h1 := g.gridOffset_lt r m i₁
  have h2 := g.gridOffset_lt r m i₂
  have hpm := pow_pos (g.period_pos r) m
  have hdiv : (g.gridOwner r m i₁).1 = (g.gridOwner r m i₂).1 := by
    have q1 := congrArg (· / g.period r ^ m) heq
    rwa [Nat.mul_comm (g.gridOwner r m i₁).1 _, Nat.mul_comm (g.gridOwner r m i₂).1 _,
      Nat.mul_add_div hpm, Nat.mul_add_div hpm,
      Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2, add_zero, add_zero] at q1
  have hmod : g.gridOffset r m i₁ = g.gridOffset r m i₂ := by
    have m1 := congrArg (· % g.period r ^ m) heq
    rwa [Nat.mul_comm (g.gridOwner r m i₁).1 _, Nat.mul_comm (g.gridOwner r m i₂).1 _,
      Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at m1
  have hpair1 : ((g.gridIndexEquiv r m).symm i₁).1 = ((g.gridIndexEquiv r m).symm i₂).1 :=
    (g.sccElem r).injective (Fin.ext hdiv)
  have hpair2 : ((g.gridIndexEquiv r m).symm i₁).2 = ((g.gridIndexEquiv r m).symm i₂).2 :=
    Fin.ext hmod
  exact (g.gridIndexEquiv r m).symm.injective (Prod.ext hpair1 hpair2)

/-- Uniform grid interval $I_{r, i}^{m+1}$ (`eq:Iri-def`, paper level $k = m + 1$). -/
noncomputable def gridInterval (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i : Fin (g.gridCount r m)) : Set ℝ :=
  Icc (g.x (g.gridOwner r m i).castSucc + (g.gridOffset r m i : ℝ) * g.gridLen r m)
      (g.x (g.gridOwner r m i).castSucc + ((g.gridOffset r m i : ℝ) + 1) * g.gridLen r m)

/-- Definitional unfolding of `gridInterval`. -/
lemma gridInterval_def (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i : Fin (g.gridCount r m)) :
    g.gridInterval r m i =
      Icc (g.x (g.gridOwner r m i).castSucc + (g.gridOffset r m i : ℝ) * g.gridLen r m)
          (g.x (g.gridOwner r m i).castSucc + ((g.gridOffset r m i : ℝ) + 1) * g.gridLen r m) := by
  rfl

/-- Global-coordinate representation of `gridInterval`. -/
theorem gridInterval_eq_global (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i : Fin (g.gridCount r m)) :
    g.gridInterval r m i =
      Icc (g.x 0 + (g.gridGlobalPos r m i : ℝ) * g.gridLen r m)
          (g.x 0 + ((g.gridGlobalPos r m i : ℝ) + 1) * g.gridLen r m) := by
  have hx := g.x_eq_add_mul_stepLen (g.gridOwner r m i).castSucc
  have hstep : g.stepLen = (g.period r : ℝ) ^ m * g.gridLen r m := by
    rw [gridLen, mul_div_cancel₀ _ (pow_pos (Nat.cast_pos.mpr (g.period_pos r)) m).ne']
  simp only [gridInterval, gridGlobalPos, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
  rw [hx, Fin.val_castSucc, hstep]
  congr 1 <;> ring

/-- At level `m = 0` ($k = 1$), $I_{r, t}^1 = I_{a_{r, t}}$ (`eq:Irt-One`). -/
theorem gridInterval_zero (g : GenAffineRFIF) (r : Fin g.sccCount) (t : Fin (g.gridCount r 0)) :
    g.gridInterval r 0 t = g.subinterval (g.gridOwner r 0 t) := by
  have hoff : g.gridOffset r 0 t = 0 := by
    have := g.gridOffset_lt r 0 t
    simp only [pow_zero] at this
    omega
  rw [gridInterval_def, hoff, g.gridLen_zero r, RFIFData.subinterval_def,
    ← g.subinterval_len_eq (g.gridOwner r 0 t)]
  simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, one_mul]
  ring_nf

/-- Every `gridInterval` is nonempty. -/
theorem gridInterval_nonempty (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i : Fin (g.gridCount r m)) : (g.gridInterval r m i).Nonempty := by
  rw [gridInterval_def]
  exact ⟨_, left_mem_Icc.mpr (by linarith [g.gridLen_pos r m])⟩

/-- Every `gridInterval` is compact. -/
theorem isCompact_gridInterval (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i : Fin (g.gridCount r m)) : IsCompact (g.gridInterval r m i) := by
  rw [gridInterval_def]; exact isCompact_Icc

/-- Every `gridInterval` has nonempty interior. -/
theorem gridInterval_interior_nonempty (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i : Fin (g.gridCount r m)) : (interior (g.gridInterval r m i)).Nonempty := by
  rw [gridInterval_def, interior_Icc]
  exact nonempty_Ioo.mpr (by linarith [g.gridLen_pos r m])

/-- `g.gridInterval r m i ⊆ g.subinterval (g.gridOwner r m i)`. -/
theorem gridInterval_subset_subinterval (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i : Fin (g.gridCount r m)) :
    g.gridInterval r m i ⊆ g.subinterval (g.gridOwner r m i) := by
  intro u hu
  rw [gridInterval_def, mem_Icc] at hu
  have hpos := g.gridLen_pos r m
  have hpow : (g.gridOffset r m i : ℝ) + 1 ≤ (g.period r : ℝ) ^ m := by
    exact_mod_cast g.gridOffset_lt r m i
  have hmul : ((g.gridOffset r m i : ℝ) + 1) * g.gridLen r m ≤ g.stepLen := by
    calc ((g.gridOffset r m i : ℝ) + 1) * g.gridLen r m
        ≤ (g.period r : ℝ) ^ m * g.gridLen r m := mul_le_mul_of_nonneg_right hpow hpos.le
      _ = g.stepLen := by
        rw [gridLen, mul_div_cancel₀ _ (pow_pos (Nat.cast_pos.mpr (g.period_pos r)) m).ne']
  rw [RFIFData.mem_subinterval_iff]
  refine ⟨?_, ?_⟩
  · have : (0 : ℝ) ≤ (g.gridOffset r m i : ℝ) * g.gridLen r m :=
      mul_nonneg (Nat.cast_nonneg _) hpos.le
    linarith [hu.1]
  · linarith [hu.2, g.subinterval_len_eq (g.gridOwner r m i)]

/-- Uniqueness of the owning subinterval `I_n` containing `gridInterval r m i`. -/
theorem eq_gridOwner_of_gridInterval_subset (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i : Fin (g.gridCount r m)) {n : Fin g.N}
    (hsub : g.gridInterval r m i ⊆ g.subinterval n) : n = g.gridOwner r m i := by
  by_contra hne
  obtain ⟨z, hz⟩ := g.gridInterval_interior_nonempty r m i
  have hIoo : z ∈ interior (g.subinterval n) ∩ interior (g.subinterval (g.gridOwner r m i)) :=
    ⟨interior_mono hsub hz, interior_mono (g.gridInterval_subset_subinterval r m i) hz⟩
  rw [RFIFData.subinterval_def, RFIFData.subinterval_def, interior_Icc, interior_Icc] at hIoo
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle := g.hx.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
    linarith [hIoo.1.2, hIoo.2.1]
  · have hle := g.hx.monotone (Fin.succ_le_castSucc_iff.mpr hgt)
    linarith [hIoo.1.1, hIoo.2.2]

/-- **Lemma `lem:Theta-simple-facts`(1)**: distinct level-`m+1` grid intervals have disjoint
interiors. -/
theorem gridInterval_disjoint_interior (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    {i j : Fin (g.gridCount r m)} (hne : i ≠ j) :
    interior (g.gridInterval r m i ∩ g.gridInterval r m j) = ∅ := by
  have hpos_ne : g.gridGlobalPos r m i ≠ g.gridGlobalPos r m j :=
    fun h ↦ hne (g.gridGlobalPos_injective r m h)
  have hlen := g.gridLen_pos r m
  rw [interior_inter, g.gridInterval_eq_global r m i, g.gridInterval_eq_global r m j,
    interior_Icc, interior_Icc]
  ext z
  simp only [mem_inter_iff, mem_Ioo, mem_empty_iff_false, iff_false, not_and]
  intro hzi hzj
  rcases lt_or_gt_of_ne hpos_ne with hlt | hgt
  · have hle : (g.gridGlobalPos r m i : ℝ) + 1 ≤ (g.gridGlobalPos r m j : ℝ) := by
      exact_mod_cast hlt
    nlinarith
  · have hle : (g.gridGlobalPos r m j : ℝ) + 1 ≤ (g.gridGlobalPos r m i : ℝ) := by
      exact_mod_cast hgt
    nlinarith

/-- Child index `i * T_r + c` at level `m + 1` corresponding to `(i, c)`. -/
noncomputable def gridChild (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i : Fin (g.gridCount r m)) (c : Fin (g.period r)) : Fin (g.gridCount r (m + 1)) :=
  ⟨i.1 * g.period r + c.1, by
    have hi := i.isLt
    have hc := c.isLt
    have hcnt : g.gridCount r (m + 1) = g.gridCount r m * g.period r := by
      simp only [gridCount, pow_succ]; ring
    rw [hcnt]
    nlinarith⟩

/-- Value formula for `gridChild`. -/
@[simp]
theorem gridChild_val (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i : Fin (g.gridCount r m)) (c : Fin (g.period r)) :
    (g.gridChild r m i c).1 = i.1 * g.period r + c.1 := by
  rfl

/-- `gridChild` is injective in `(i, c)`. -/
theorem gridChild_injective (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ) :
    Function.Injective (fun p : Fin (g.gridCount r m) × Fin (g.period r) ↦
      g.gridChild r m p.1 p.2) := by
  rintro ⟨i₁, c₁⟩ ⟨i₂, c₂⟩ heq
  have hv := congrArg Fin.val heq
  rw [gridChild_val, gridChild_val] at hv
  have hT := g.period_pos r
  have hi : i₁.1 = i₂.1 := by
    have q := congrArg (· / g.period r) hv
    rwa [Nat.mul_comm i₁.1 _, Nat.mul_comm i₂.1 _, Nat.mul_add_div hT, Nat.mul_add_div hT,
      Nat.div_eq_of_lt c₁.isLt, Nat.div_eq_of_lt c₂.isLt, add_zero, add_zero] at q
  have hc : c₁.1 = c₂.1 := by
    have m_eq := congrArg (· % g.period r) hv
    rwa [Nat.mul_comm i₁.1 _, Nat.mul_comm i₂.1 _, Nat.mul_add_mod, Nat.mul_add_mod,
      Nat.mod_eq_of_lt c₁.isLt, Nat.mod_eq_of_lt c₂.isLt] at m_eq
  exact Prod.ext (Fin.ext hi) (Fin.ext hc)

/-- Every index `i' : Fin (g.gridCount r (m + 1))` is `g.gridChild r m i c` for some `(i, c)`. -/
theorem exists_gridChild_eq (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i' : Fin (g.gridCount r (m + 1))) :
    ∃ (i : Fin (g.gridCount r m)) (c : Fin (g.period r)), i' = g.gridChild r m i c := by
  have hT := g.period_pos r
  have hcnt : g.gridCount r (m + 1) = g.gridCount r m * g.period r := by
    simp only [gridCount, pow_succ]; ring
  have hdiv : i'.1 / g.period r < g.gridCount r m :=
    (Nat.div_lt_iff_lt_mul hT).mpr (hcnt ▸ i'.isLt)
  refine ⟨⟨i'.1 / g.period r, hdiv⟩, ⟨i'.1 % g.period r, Nat.mod_lt _ hT⟩, Fin.ext ?_⟩
  rw [gridChild_val]
  exact (Nat.div_add_mod' i'.1 (g.period r)).symm

/-- Owner of `gridChild r m i c` equals `gridOwner r m i`. -/
theorem gridOwner_gridChild (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i : Fin (g.gridCount r m)) (c : Fin (g.period r)) :
    g.gridOwner r (m + 1) (g.gridChild r m i c) = g.gridOwner r m i := by
  have hpow : g.period r ^ (m + 1) = g.period r ^ m * g.period r := pow_succ _ _
  have hT_pos := g.period_pos r
  have h1 : (g.gridChild r m i c).1 / g.period r ^ (m + 1) = i.1 / g.period r ^ m := by
    rw [gridChild_val, hpow, mul_comm (g.period r ^ m) (g.period r),
      ← Nat.div_div_eq_div_mul, Nat.mul_comm i.1 (g.period r), Nat.mul_add_div hT_pos,
      Nat.div_eq_of_lt c.isLt, add_zero]
  have hf1 : ((g.gridIndexEquiv r (m + 1)).symm (g.gridChild r m i c)).1 =
      ((g.gridIndexEquiv r m).symm i).1 := by
    ext
    change (g.gridChild r m i c).1 / g.period r ^ (m + 1) = i.1 / g.period r ^ m
    exact h1
  simp only [gridOwner, hf1]

/-- Offset formula `gridOffset (gridChild i c) = gridOffset i * T_r + c`. -/
theorem gridOffset_gridChild (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i : Fin (g.gridCount r m)) (c : Fin (g.period r)) :
    g.gridOffset r (m + 1) (g.gridChild r m i c) = g.gridOffset r m i * g.period r + c.1 := by
  have hT := g.period_pos r
  have hpow : g.period r ^ (m + 1) = g.period r ^ m * g.period r := pow_succ _ _
  change (g.gridChild r m i c).1 % g.period r ^ (m + 1) =
    (i.1 % g.period r ^ m) * g.period r + c.1
  rw [gridChild_val, hpow]
  have hdiv := Nat.div_add_mod i.1 (g.period r ^ m)
  calc (i.1 * g.period r + c.1) % (g.period r ^ m * g.period r)
      = ((g.period r ^ m * (i.1 / g.period r ^ m) + i.1 % g.period r ^ m) *
          g.period r + c.1) % (g.period r ^ m * g.period r) := by rw [hdiv]
    _ = ((g.period r ^ m * g.period r) * (i.1 / g.period r ^ m) +
          (i.1 % g.period r ^ m * g.period r + c.1)) % (g.period r ^ m * g.period r) := by ring_nf
    _ = (i.1 % g.period r ^ m * g.period r + c.1) % (g.period r ^ m * g.period r) :=
      Nat.mul_add_mod _ _ _
    _ = i.1 % g.period r ^ m * g.period r + c.1 := by
      refine Nat.mod_eq_of_lt ?_
      have h1 := Nat.mod_lt i.1 (pow_pos hT m)
      have h2 := c.isLt
      nlinarith

/-- Explicit endpoint formula for `gridInterval` of a child. -/
theorem gridInterval_gridChild (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i : Fin (g.gridCount r m)) (c : Fin (g.period r)) :
    g.gridInterval r (m + 1) (g.gridChild r m i c) =
      Icc (g.x (g.gridOwner r m i).castSucc +
            (g.gridOffset r m i : ℝ) * g.gridLen r m + (c.1 : ℝ) * g.gridLen r (m + 1))
          (g.x (g.gridOwner r m i).castSucc +
            (g.gridOffset r m i : ℝ) * g.gridLen r m + ((c.1 : ℝ) + 1) * g.gridLen r (m + 1)) := by
  have hT_ne : ((g.period r : ℝ)) ≠ 0 := (Nat.cast_pos.mpr (g.period_pos r)).ne'
  have hlen : g.gridLen r m = (g.period r : ℝ) * g.gridLen r (m + 1) := by
    rw [g.gridLen_succ, mul_div_cancel₀ _ hT_ne]
  simp only [gridInterval_def, g.gridOwner_gridChild, g.gridOffset_gridChild, Nat.cast_add,
    Nat.cast_mul, hlen]
  congr 1 <;> ring

/-- Child interval inclusion `I_{r, child(i,c)}^{m+2} ⊆ I_{r, i}^{m+1}`. -/
theorem gridInterval_gridChild_subset (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i : Fin (g.gridCount r m)) (c : Fin (g.period r)) :
    g.gridInterval r (m + 1) (g.gridChild r m i c) ⊆ g.gridInterval r m i := by
  rw [gridInterval_gridChild, gridInterval_def]
  have hlen := g.gridLen_pos r (m + 1)
  have hT_ne : ((g.period r : ℝ)) ≠ 0 := (Nat.cast_pos.mpr (g.period_pos r)).ne'
  have hlen_m : g.gridLen r m = (g.period r : ℝ) * g.gridLen r (m + 1) := by
    rw [g.gridLen_succ, mul_div_cancel₀ _ hT_ne]
  have hc_le : (c.1 : ℝ) + 1 ≤ (g.period r : ℝ) := by exact_mod_cast c.isLt
  intro y hy
  refine ⟨by nlinarith [hy.1, Nat.cast_nonneg (α := ℝ) c.1], ?_⟩
  calc y ≤ g.x (g.gridOwner r m i).castSucc + (g.gridOffset r m i : ℝ) * g.gridLen r m +
        ((c.1 : ℝ) + 1) * g.gridLen r (m + 1) := hy.2
    _ ≤ g.x (g.gridOwner r m i).castSucc + (g.gridOffset r m i : ℝ) * g.gridLen r m +
        (g.period r : ℝ) * g.gridLen r (m + 1) := by nlinarith
    _ = g.x (g.gridOwner r m i).castSucc + ((g.gridOffset r m i : ℝ) + 1) * g.gridLen r m := by
      rw [← hlen_m]; ring

/-- Partition identity $I_{r, i}^{m+1} = \bigcup_{c : \mathrm{Fin}\, T_r} I_{r, child(i,c)}^{m+2}$
(`L514`). -/
theorem iUnion_gridInterval_gridChild (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i : Fin (g.gridCount r m)) :
    (⋃ c : Fin (g.period r), g.gridInterval r (m + 1) (g.gridChild r m i c)) =
      g.gridInterval r m i := by
  refine Subset.antisymm (iUnion_subset (g.gridInterval_gridChild_subset r m i)) fun y hy ↦ ?_
  rw [gridInterval_def] at hy
  have hlen := g.gridLen_pos r (m + 1)
  have hT_pos : 0 < g.period r := g.period_pos r
  have hlen_m : g.gridLen r m = (g.period r : ℝ) * g.gridLen r (m + 1) := by
    rw [g.gridLen_succ, mul_div_cancel₀ _ (Nat.cast_pos.mpr hT_pos).ne']
  set base := g.x (g.gridOwner r m i).castSucc + (g.gridOffset r m i : ℝ) * g.gridLen r m
  have hy_ge : 0 ≤ (y - base) / g.gridLen r (m + 1) :=
    div_nonneg (by linarith [hy.1]) hlen.le
  have hy_le : (y - base) / g.gridLen r (m + 1) ≤ (g.period r : ℝ) := by
    rw [div_le_iff₀ hlen, ← hlen_m]
    linarith [hy.2]
  set k := min (⌊(y - base) / g.gridLen r (m + 1)⌋₊) (g.period r - 1)
  have hk_lt : k < g.period r := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hT_pos zero_lt_one)
  refine mem_iUnion.mpr ⟨⟨k, hk_lt⟩, ?_⟩
  rw [gridInterval_gridChild]
  change base + (k : ℝ) * g.gridLen r (m + 1) ≤ y ∧
      y ≤ base + ((k : ℝ) + 1) * g.gridLen r (m + 1)
  rcases le_or_gt (g.period r - 1) ⌊(y - base) / g.gridLen r (m + 1)⌋₊ with hge | hlt
  · have hk_eq : k = g.period r - 1 := min_eq_right hge
    have hk_real : (k : ℝ) = (g.period r : ℝ) - 1 := by
      rw [hk_eq, Nat.cast_sub hT_pos, Nat.cast_one]
    have hfl : ((g.period r - 1 : ℕ) : ℝ) ≤ (y - base) / g.gridLen r (m + 1) :=
      le_trans (by exact_mod_cast hge) (Nat.floor_le hy_ge)
    rw [hk_real]
    refine ⟨?_, ?_⟩
    · have := (le_div_iff₀ hlen).mp hfl
      rw [Nat.cast_sub hT_pos, Nat.cast_one] at this
      linarith
    · rw [sub_add_cancel, ← hlen_m]
      linarith [hy.2]
  · have hk_eq : k = ⌊(y - base) / g.gridLen r (m + 1)⌋₊ := min_eq_left hlt.le
    rw [hk_eq]
    have hlo : (⌊(y - base) / g.gridLen r (m + 1)⌋₊ : ℝ) ≤
        (y - base) / g.gridLen r (m + 1) :=
      Nat.floor_le hy_ge
    have hhi : (y - base) / g.gridLen r (m + 1) <
        (⌊(y - base) / g.gridLen r (m + 1)⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    exact ⟨by nlinarith [(le_div_iff₀ hlen).mp hlo], by nlinarith [(div_lt_iff₀ hlen).mp hhi]⟩

/-- The inverse domain interval $D_{r, i}^{m+1} := L_n^{-1}(I_{r, i}^{m+1})$ (`L387`) where `n` is
the owner of $I_{r, i}^{m+1}$. -/
noncomputable def gridDomain (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i : Fin (g.gridCount r m)) : Set ℝ :=
  g.toRFIFData.domainMapInv (g.gridOwner r m i) '' g.gridInterval r m i

/-- Definitional unfolding of `gridDomain`. -/
lemma gridDomain_def (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i : Fin (g.gridCount r m)) :
    g.gridDomain r m i =
      g.toRFIFData.domainMapInv (g.gridOwner r m i) '' g.gridInterval r m i := by
  rfl

/-- At `m = 0` ($k = 1$), $D_{r, t}^1 = D_{a_{r, t}}$ (`lem:Theta-simple-facts(5)`). -/
theorem gridDomain_zero (g : GenAffineRFIF) (r : Fin g.sccCount) (t : Fin (g.gridCount r 0)) :
    g.gridDomain r 0 t = g.domainInterval (g.gridOwner r 0 t) := by
  rw [gridDomain, g.gridInterval_zero r t]
  exact (g.toRFIFData.bijOn_domainMapInv (g.gridOwner r 0 t)).image_eq

/-- Every `gridDomain r m i` is contained in `D_{owner(i)}`. -/
theorem gridDomain_subset_domainInterval (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i : Fin (g.gridCount r m)) :
    g.gridDomain r m i ⊆ g.domainInterval (g.gridOwner r m i) := by
  rintro u ⟨v, hv, rfl⟩
  exact g.toRFIFData.domainMapInv_mem_domainInterval _ (g.gridInterval_subset_subinterval r m i hv)

/-- `L_{owner(i)} '' D_{r, i}^{m+1} = I_{r, i}^{m+1}`. -/
theorem image_L_gridDomain (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i : Fin (g.gridCount r m)) :
    g.L (g.gridOwner r m i) '' g.gridDomain r m i = g.gridInterval r m i := by
  ext v
  simp only [gridDomain, mem_image]
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    have hw_sub := g.gridInterval_subset_subinterval r m i hw
    rwa [g.toRFIFData.domainMap_domainMapInv _ hw_sub]
  · intro hv
    have hv_sub := g.gridInterval_subset_subinterval r m i hv
    exact ⟨g.toRFIFData.domainMapInv (g.gridOwner r m i) v, ⟨v, hv, rfl⟩,
      g.toRFIFData.domainMap_domainMapInv _ hv_sub⟩

/-- Helper: `L_n` (`n ∈ Λ_r`) maps a level-`m` global cell inside `D_n` onto the level-`(m+1)`
grid interval owned by `n` with the corresponding offset. -/
private lemma image_L_gridCell_of_mem (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    {t : Fin (g.sccCard r)} (k : ℕ)
    (hk_lo : (g.l (g.sccElem r t)).1 * g.period r ^ m ≤ k)
    (hk_hi : k + 1 ≤ (g.r (g.sccElem r t)).1 * g.period r ^ m) :
    let n := g.sccElem r t
    let j := if 0 < g.a n then k - (g.l n).1 * g.period r ^ m
      else (g.r n).1 * g.period r ^ m - 1 - k
    ∃ hj : j < g.period r ^ (m + 1),
      g.L n '' Icc (g.x 0 + (k : ℝ) * g.gridLen r m)
                   (g.x 0 + ((k : ℝ) + 1) * g.gridLen r m) =
        g.gridInterval r (m + 1) (g.gridIndexEquiv r (m + 1) (t, ⟨j, hj⟩)) := by
  intro n j
  have hn : n ∈ g.toRFIFData.scc r := g.sccElem_mem_scc r t
  have hT_pos := g.period_pos r
  have hT_ne : (g.period r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT_pos).ne'
  have hpow_ne : (g.period r : ℝ) ^ m ≠ 0 := (pow_pos (Nat.cast_pos.mpr hT_pos) m).ne'
  have hpow1_ne : (g.period r : ℝ) ^ (m + 1) ≠ 0 :=
    (pow_pos (Nat.cast_pos.mpr hT_pos) (m + 1)).ne'
  have hstep : g.stepLen = (g.period r : ℝ) ^ m * g.gridLen r m := by
    rw [gridLen, mul_div_cancel₀ _ hpow_ne]
  have hsub_lr :
      (g.r n).1 * g.period r ^ m - (g.l n).1 * g.period r ^ m = g.period r ^ (m + 1) := by
    rw [← Nat.sub_mul, g.r_sub_l_eq_period r hn, pow_succ']
  have hk_lo' : (g.l n).1 * g.period r ^ m ≤ k := hk_lo
  have hk_hi' : k + 1 ≤ (g.r n).1 * g.period r ^ m := hk_hi
  have hj_lt : j < g.period r ^ (m + 1) := by
    dsimp only [j]
    split_ifs <;> omega
  refine ⟨hj_lt, ?_⟩
  let i' : Fin (g.gridCount r (m + 1)) := g.gridIndexEquiv r (m + 1) (t, ⟨j, hj_lt⟩)
  have hown : g.gridOwner r (m + 1) i' = n := by
    simp only [gridOwner, i', Equiv.symm_apply_apply, n]
  have hoff : g.gridOffset r (m + 1) i' = j := by
    simp only [gridOffset, i', Equiv.symm_apply_apply]
  have hlen_m := g.gridLen_pos r m
  have ha_abs := g.abs_a_eq_inv_period r hn
  have hl_eq :
      g.x (g.l n) = g.x 0 + (((g.l n).1 * g.period r ^ m : ℕ) : ℝ) * g.gridLen r m := by
    rw [g.x_eq_add_mul_stepLen (g.l n), hstep, Nat.cast_mul, Nat.cast_pow]; ring
  rcases g.domainMap_cases n with ⟨ha, hL_form, _, _⟩ | ⟨ha, hL_form, _, _⟩
  · have hj_eq : j = k - (g.l n).1 * g.period r ^ m := ite_eq_left_iff.mpr fun h ↦ absurd ha h
    have ha_eq : g.a n = (g.period r : ℝ)⁻¹ := by rwa [abs_of_pos ha] at ha_abs
    have hmul_len : g.a n * g.gridLen r m = g.gridLen r (m + 1) := by
      rw [ha_eq, g.gridLen_succ, div_eq_inv_mul]
    rw [g.image_L_Icc n, ite_eq_left_iff.mpr fun h ↦ absurd ha h, gridInterval_def, hown, hoff,
      hj_eq]
    have hj_cast : ((k - (g.l n).1 * g.period r ^ m : ℕ) : ℝ) =
        (k : ℝ) - ((g.l n).1 * g.period r ^ m : ℕ) := Nat.cast_sub hk_lo'
    have hc1 : g.L n (g.x 0 + (k : ℝ) * g.gridLen r m) =
        g.x n.castSucc + ((k - (g.l n).1 * g.period r ^ m : ℕ) : ℝ) * g.gridLen r (m + 1) := by
      rw [hL_form, hl_eq, hj_cast, ← hmul_len]; ring
    have hc2 : g.L n (g.x 0 + ((k : ℝ) + 1) * g.gridLen r m) =
        g.x n.castSucc + (((k - (g.l n).1 * g.period r ^ m : ℕ) : ℝ) + 1) *
          g.gridLen r (m + 1) := by
      rw [hL_form, hl_eq, hj_cast, ← hmul_len]; ring
    rw [hc1, hc2]
  · have hj_eq : j = (g.r n).1 * g.period r ^ m - 1 - k :=
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_gt ha)
    have ha_eq : g.a n = -(g.period r : ℝ)⁻¹ := by
      rw [abs_of_neg ha] at ha_abs; linarith
    have hmul_len : (-g.a n) * g.gridLen r m = g.gridLen r (m + 1) := by
      rw [ha_eq, neg_neg, g.gridLen_succ, div_eq_inv_mul]
    rw [g.image_L_Icc n, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_gt ha),
      gridInterval_def, hown, hoff, hj_eq]
    have hxn : g.x n.succ = g.x n.castSucc + (g.period r : ℝ) ^ (m + 1) * g.gridLen r (m + 1) := by
      have hsub_len := g.subinterval_len_eq n
      have hstep1 : g.stepLen = (g.period r : ℝ) ^ (m + 1) * g.gridLen r (m + 1) := by
        rw [gridLen, mul_div_cancel₀ _ hpow1_ne]
      linarith
    have hrc : ((g.r n).1 * g.period r ^ m : ℝ) =
        ((g.l n).1 * g.period r ^ m : ℕ) + (g.period r : ℝ) ^ (m + 1) := by
      have hr_sub :
          (g.r n).1 * g.period r ^ m = (g.l n).1 * g.period r ^ m + g.period r ^ (m + 1) := by
        omega
      exact_mod_cast hr_sub
    have hk1 : k ≤ (g.r n).1 * g.period r ^ m - 1 := by omega
    have hj_cast : (((g.r n).1 * g.period r ^ m - 1 - k : ℕ) : ℝ) =
        ((g.r n).1 * g.period r ^ m : ℕ) - 1 - (k : ℝ) := by
      rw [Nat.cast_sub hk1, Nat.cast_sub (by omega : 1 ≤ (g.r n).1 * g.period r ^ m), Nat.cast_one]
    have hc1 : g.L n (g.x 0 + ((k : ℝ) + 1) * g.gridLen r m) =
        g.x n.castSucc + (((g.r n).1 * g.period r ^ m - 1 - k : ℕ) : ℝ) *
          g.gridLen r (m + 1) := by
      rw [hL_form, hl_eq, hxn, hj_cast, ← hmul_len]
      push_cast at hrc ⊢
      have hrc' : ((g.r n).1 : ℝ) * (g.period r : ℝ) ^ m =
          ((g.l n).1 : ℝ) * (g.period r : ℝ) ^ m + (g.period r : ℝ) ^ (m + 1) := hrc
      rw [hrc']
      ring
    have hc2 : g.L n (g.x 0 + (k : ℝ) * g.gridLen r m) =
        g.x n.castSucc + ((((g.r n).1 * g.period r ^ m - 1 - k : ℕ) : ℝ) + 1) *
          g.gridLen r (m + 1) := by
      rw [hL_form, hl_eq, hxn, hj_cast, ← hmul_len]
      push_cast at hrc ⊢
      have hrc' : ((g.r n).1 : ℝ) * (g.period r : ℝ) ^ m =
          ((g.l n).1 : ℝ) * (g.period r : ℝ) ^ m + (g.period r : ℝ) ^ (m + 1) := hrc
      rw [hrc']
      ring
    rw [hc1, hc2]

/-- `L_n` (`n ∈ Λ_r`) maps a level-`m` global cell inside `D_n` onto a level-`(m+1)` grid
interval owned by `n`. -/
theorem image_L_gridCell (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    {n : Fin g.N} (hn : n ∈ g.toRFIFData.scc r) (k : ℕ)
    (hk_lo : (g.l n).1 * g.period r ^ m ≤ k)
    (hk_hi : k + 1 ≤ (g.r n).1 * g.period r ^ m) :
    ∃ (i' : Fin (g.gridCount r (m + 1))), g.gridOwner r (m + 1) i' = n ∧
      g.L n '' Icc (g.x 0 + (k : ℝ) * g.gridLen r m)
                   (g.x 0 + ((k : ℝ) + 1) * g.gridLen r m) = g.gridInterval r (m + 1) i' := by
  obtain ⟨t, rfl⟩ := g.exists_sccElem_eq_of_mem_scc r hn
  obtain ⟨hj, him⟩ := g.image_L_gridCell_of_mem r m k hk_lo hk_hi
  let j := if 0 < g.a (g.sccElem r t) then k - (g.l (g.sccElem r t)).1 * g.period r ^ m
    else (g.r (g.sccElem r t)).1 * g.period r ^ m - 1 - k
  refine ⟨g.gridIndexEquiv r (m + 1) (t, ⟨j, hj⟩), ?_, him⟩
  simp only [gridOwner, Equiv.symm_apply_apply]

/-- **Equation `eq:Theta-simple-facts-1`** (global cell form): for every level-`(m+2)` grid
interval ($k = m + 1 \ge 1$), its inverse domain $D_{r, i'}^{m+2} = L_n^{-1}(I_{r, i'}^{m+2})$ is
a level-`(m+1)` global grid cell contained in $D_n$. -/
theorem gridDomain_succ_eq_cell (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i' : Fin (g.gridCount r (m + 1))) :
    ∃ k : ℕ,
      (g.l (g.gridOwner r (m + 1) i')).1 * g.period r ^ m ≤ k ∧
      k + 1 ≤ (g.r (g.gridOwner r (m + 1) i')).1 * g.period r ^ m ∧
      g.gridDomain r (m + 1) i' =
        Icc (g.x 0 + (k : ℝ) * g.gridLen r m)
            (g.x 0 + ((k : ℝ) + 1) * g.gridLen r m) := by
  let t := ((g.gridIndexEquiv r (m + 1)).symm i').1
  let j_fin := ((g.gridIndexEquiv r (m + 1)).symm i').2
  let n := g.sccElem r t
  have hn : n ∈ g.toRFIFData.scc r := g.sccElem_mem_scc r t
  have hown_eq : g.gridOwner r (m + 1) i' = n := rfl
  have hj_lt : j_fin.1 < g.period r ^ (m + 1) := j_fin.isLt
  have hsub_lr :
      (g.r n).1 * g.period r ^ m - (g.l n).1 * g.period r ^ m = g.period r ^ (m + 1) := by
    rw [← Nat.sub_mul, g.r_sub_l_eq_period r hn, pow_succ']
  let k : ℕ := if 0 < g.a n then (g.l n).1 * g.period r ^ m + j_fin.1
    else (g.r n).1 * g.period r ^ m - 1 - j_fin.1
  have hk_lo : (g.l n).1 * g.period r ^ m ≤ k := by
    dsimp only [k]; split_ifs <;> omega
  have hk_hi : k + 1 ≤ (g.r n).1 * g.period r ^ m := by
    dsimp only [k]; split_ifs <;> omega
  refine ⟨k, hown_eq ▸ hk_lo, hown_eq ▸ hk_hi, ?_⟩
  obtain ⟨hj, him⟩ := g.image_L_gridCell_of_mem r m k hk_lo hk_hi
  have hj_back : (if 0 < g.a n then k - (g.l n).1 * g.period r ^ m
      else (g.r n).1 * g.period r ^ m - 1 - k) = j_fin.1 := by
    dsimp only [k]; split_ifs with ha <;> omega
  have hi'_eq : g.gridIndexEquiv r (m + 1) (t, ⟨_, hj⟩) = i' := by
    apply (g.gridIndexEquiv r (m + 1)).symm.injective
    rw [Equiv.symm_apply_apply]
    ext
    · rfl
    · exact hj_back
  rw [hi'_eq] at him
  have hcell_sub : Icc (g.x 0 + (k : ℝ) * g.gridLen r m)
      (g.x 0 + ((k : ℝ) + 1) * g.gridLen r m) ⊆ g.domainInterval n := by
    have hpow_ne : (g.period r : ℝ) ^ m ≠ 0 :=
      (pow_pos (Nat.cast_pos.mpr (g.period_pos r)) m).ne'
    have hstep : g.stepLen = (g.period r : ℝ) ^ m * g.gridLen r m := by
      rw [gridLen, mul_div_cancel₀ _ hpow_ne]
    have hlen_m := g.gridLen_pos r m
    intro u hu
    rw [RFIFData.mem_domainInterval_iff, g.x_eq_add_mul_stepLen (g.l n),
      g.x_eq_add_mul_stepLen (g.r n), hstep]
    have h1 : ((g.l n).1 : ℝ) * (g.period r : ℝ) ^ m ≤ (k : ℝ) := by exact_mod_cast hk_lo
    have h2 : (k : ℝ) + 1 ≤ ((g.r n).1 : ℝ) * (g.period r : ℝ) ^ m := by exact_mod_cast hk_hi
    refine ⟨?_, ?_⟩ <;> nlinarith [hu.1, hu.2]
  rw [gridDomain, hown_eq, ← him, g.image_domainMapInv_image_L n hcell_sub]

/-- **Equation `eq:Theta-simple-facts-1`** (`L504-L507`): for every $i' \in \mathrm{Fin}(d_r
T_r^{m+1})$, there exist $n_i \in \mathrm{Fin}\, N$ and $p_i \in \mathrm{Fin}(T_r^m)$ such that
$D_{r, i'}^{m+2} = [x_{n_i} + p_i \varepsilon_{r, m+1}, x_{n_i} + (p_i + 1) \varepsilon_{r, m+1}]$.
-/
theorem gridDomain_succ_eq_sub_cell (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i' : Fin (g.gridCount r (m + 1))) :
    ∃ (n_i : Fin g.N) (p_i : Fin (g.period r ^ m)),
      g.gridDomain r (m + 1) i' =
        Icc (g.x n_i.castSucc + (p_i.1 : ℝ) * g.gridLen r m)
            (g.x n_i.castSucc + ((p_i.1 : ℝ) + 1) * g.gridLen r m) := by
  obtain ⟨k, _, hk_hi, hcell⟩ := g.gridDomain_succ_eq_cell r m i'
  have hpm_pos : 0 < g.period r ^ m := pow_pos (g.period_pos r) m
  have hr_le : (g.r (g.gridOwner r (m + 1) i')).1 ≤ g.N :=
    Nat.le_of_lt_succ (g.r (g.gridOwner r (m + 1) i')).isLt
  have hk_lt_mul : k < g.N * g.period r ^ m := by
    have hlt : k < (g.r (g.gridOwner r (m + 1) i')).1 * g.period r ^ m := by omega
    exact lt_of_lt_of_le hlt (Nat.mul_le_mul_right _ hr_le)
  have hni_lt : k / g.period r ^ m < g.N := (Nat.div_lt_iff_lt_mul hpm_pos).mpr hk_lt_mul
  refine ⟨⟨k / g.period r ^ m, hni_lt⟩, ⟨k % g.period r ^ m, Nat.mod_lt k hpm_pos⟩, ?_⟩
  rw [hcell]
  rw [g.x_eq_add_mul_stepLen (Fin.castSucc (⟨k / g.period r ^ m, hni_lt⟩ : Fin g.N)),
    Fin.val_castSucc]
  have hstep : g.stepLen = (g.period r : ℝ) ^ m * g.gridLen r m := by
    rw [gridLen, mul_div_cancel₀ _ (pow_pos (Nat.cast_pos.mpr (g.period_pos r)) m).ne']
  have hk_eq : k = (k / g.period r ^ m) * g.period r ^ m + k % g.period r ^ m :=
    (Nat.div_add_mod' k (g.period r ^ m)).symm
  have hk_real : (k : ℝ) =
      ((k / g.period r ^ m : ℕ) : ℝ) * (g.period r : ℝ) ^ m + ((k % g.period r ^ m : ℕ) : ℝ) := by
    exact_mod_cast hk_eq
  rw [hk_real, hstep]
  congr 1 <;> ring

end GridDefinitions

end GenAffineRFIF

end Papers.arxiv_2510_02754
