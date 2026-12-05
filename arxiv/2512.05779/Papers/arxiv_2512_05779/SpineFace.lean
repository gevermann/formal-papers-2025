module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Huszár, Clément Maria, "On Sparse
   Representations of 3-Manifolds", arXiv:2512.05779 (v2), https://arxiv.org/abs/2512.05779,
   DOI: https://doi.org/10.4230/LIPIcs.SoCG.2026.58. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_05779.IteratedRadicals

/-!
# Triangulating Polygonal Spine 2-Faces, Interior-Side Pairing, and Vertex-Corner Link Orbits

This module formalizes the combinatorial triangulation of a $k$-gon $2$-face $F$ of the dual spine
$S(\mathcal{T})$, its annulus sector parameters and discrepancy witness, its explicit interior-side
pairing involution, and its vertex-corner link orbits (`retriangulate.tex`, lines 35–46, 73–90, and
149) in Kristóf Huszár and Clément Maria, *On Sparse Representations of 3-Manifolds*
(`arXiv:2512.05779v2`), under standard Lean axioms:

1. **Spine $2$-face parameters (`spineDegreeParam`, `paperRingParam`, `spineRingCount`)**: proves
   `not_annulus_lower_bound_of_sqrt_add_four` showing $m = \lfloor\sqrt{k}\rfloor + 4$ violates
   $(m - 1)(d_F - 1) < k$ for all $k \ge 1$, and proves $(m_F - 1)(d_F - 1) < k \le m_F (d_F - 1)$
   (`annulus_bounds_of_gt_nine`) and $m_F \le \lfloor\sqrt{k}\rfloor + 2 \le
   \lfloor\sqrt{k}\rfloor + 4$ (`spineRingCount_le_sqrt_add_two_all`,
   `spineRingCount_le_paperRingParam`) for $m_F = \lceil k / \lfloor\sqrt{k}\rfloor \rceil$
   ($k > 9$).
2. **Vertices and oriented triangles (`SpineFaceVert k`, `SpineFaceTri k`)**: $k + m_F + 1$
   vertices (`card_spineFaceVert`), $k + 2 m_F$ triangles (`card_spineFaceTri`), and injective
   triangle vertex maps for $k \ge 2$ (`SpineFaceTri.verts_injective`).
3. **Interior-side pairing and corner link orbits (`interiorSidePartner`)**: fixed-point-free
   orientation-reversing involution (`interiorSidePartner_ne`, `interiorSidePartner_verts`), single
   cyclic orbits at `.center` (`exists_iterate_centerCornerStep`) and `.ring l`
   (`exists_iterate_ringCornerStep`), and open chains of length $2$ or $3$ at `.bdry i`
   (`bdryCorner_chain`, `card_spineFaceCornerAt_bdry`).

The $1$-skeleton `spineFaceGraph k` and Proposition 7 are formalized in
`Papers.arxiv_2512_05779.SpineFaceGraph`.

## Main declarations

* `Papers.arxiv_2512_05779.spineDegreeParam`, `Papers.arxiv_2512_05779.paperRingParam`,
  `Papers.arxiv_2512_05779.spineRingCount`,
  `Papers.arxiv_2512_05779.not_annulus_lower_bound_of_sqrt_add_four`,
  `Papers.arxiv_2512_05779.annulus_bounds_of_gt_nine`,
  `Papers.arxiv_2512_05779.spineRingCount_le_sqrt_add_two_all`.
* `Papers.arxiv_2512_05779.SpineFaceVert`, `Papers.arxiv_2512_05779.SpineFaceTri`,
  `Papers.arxiv_2512_05779.SpineFaceTri.verts`,
  `Papers.arxiv_2512_05779.SpineFaceTri.verts_injective`.
* `Papers.arxiv_2512_05779.SpineFaceInteriorSide`,
  `Papers.arxiv_2512_05779.interiorSidePartner`,
  `Papers.arxiv_2512_05779.interiorSidePartner_involutive`,
  `Papers.arxiv_2512_05779.interiorSidePartner_ne`,
  `Papers.arxiv_2512_05779.interiorSidePartner_verts`.
* `Papers.arxiv_2512_05779.SpineFaceCornerAt`, `Papers.arxiv_2512_05779.centerCornerStep`,
  `Papers.arxiv_2512_05779.ringCornerStep`, `Papers.arxiv_2512_05779.bdryCorner_chain`,
  `Papers.arxiv_2512_05779.exists_iterate_centerCornerStep`,
  `Papers.arxiv_2512_05779.exists_iterate_ringCornerStep`,
  `Papers.arxiv_2512_05779.card_spineFaceCornerAt_bdry`.

## Source correspondence & formalization notes

* `retriangulate.tex`, lines 35–46, 73–90, and 149: line 38 requires $(m - 1)(d - 1) < k \le
  m(d - 1)$, whereas line 149 sets $m = \lfloor\sqrt{k}\rfloor + 4$ and
  $d = \lfloor\sqrt{k}\rfloor + 1$, giving $(m - 1)(d - 1) \ge k$ for all $k \ge 1$
  (`not_annulus_lower_bound_of_sqrt_add_four`). Using $m_F = \lceil k / \lfloor\sqrt{k}\rfloor
  \rceil$ for $k > 9$ (`spineRingCount`) satisfies both `annulus_bounds_of_gt_nine` and
  `spineRingCount_le_paperRingParam`.
-/

public section

namespace Papers.arxiv_2512_05779

/-! ### 1. Spine 2-Face Parameters and Annulus Sector Bounds -/

/-- Sector degree parameter $d_F = \lfloor\sqrt{k}\rfloor + 1$ (`retriangulate.tex`, line 149). -/
def spineDegreeParam (k : ℕ) : ℕ := Nat.sqrt k + 1
theorem spineDegreeParam_def (k : ℕ) : spineDegreeParam k = Nat.sqrt k + 1 := by rfl

/-- Unadjusted ring-count formula $\lfloor\sqrt{k}\rfloor + 4$ (`retriangulate.tex`, line 149). -/
def paperRingParam (k : ℕ) : ℕ := Nat.sqrt k + 4
theorem paperRingParam_def (k : ℕ) : paperRingParam k = Nat.sqrt k + 4 := by rfl

/-- **Discrepancy counterexample (`retriangulate.tex`, line 38 vs line 149)**:
for every $k \ge 1$, $m = \lfloor\sqrt{k}\rfloor + 4$ and $d = \lfloor\sqrt{k}\rfloor + 1$ violate
$(m - 1)(d - 1) < k$. -/
theorem not_annulus_lower_bound_of_sqrt_add_four {k : ℕ} (hk : 1 ≤ k) :
    ¬ (paperRingParam k - 1) * (spineDegreeParam k - 1) < k := by
  have hs : 1 ≤ Nat.sqrt k := Nat.sqrt_pos.mpr hk
  have hlt : k < (Nat.sqrt k + 1) * (Nat.sqrt k + 1) := Nat.lt_succ_sqrt k
  rw [paperRingParam_def, spineDegreeParam_def]
  change ¬ (Nat.sqrt k + 3) * Nat.sqrt k < k; nlinarith

/-- Sharp inner-ring vertex count $m_F$: $0$ for $k \le 9$, and
$\lceil k / \lfloor\sqrt{k}\rfloor \rceil$ for $k > 9$ (`retriangulate.tex`, lines 37–39). -/
def spineRingCount (k : ℕ) : ℕ := if k ≤ 9 then 0 else (k + Nat.sqrt k - 1) / Nat.sqrt k
theorem spineRingCount_def (k : ℕ) :
    spineRingCount k = if k ≤ 9 then 0 else (k + Nat.sqrt k - 1) / Nat.sqrt k := by rfl

@[simp] lemma spineRingCount_of_le_nine {k : ℕ} (hk : k ≤ 9) : spineRingCount k = 0 := by
  simp [spineRingCount, hk]
lemma spineRingCount_of_gt_nine {k : ℕ} (hk : 9 < k) :
    spineRingCount k = (k + Nat.sqrt k - 1) / Nat.sqrt k := by
  simp [spineRingCount, show ¬ k ≤ 9 by omega]
private lemma three_le_sqrt_of_gt_nine {k : ℕ} (hk : 9 < k) : 3 ≤ Nat.sqrt k :=
  Nat.le_sqrt.mpr (by omega)

lemma spineRingCount_eq_div_add_one {k : ℕ} (hk : 9 < k) :
    spineRingCount k = (k - 1) / Nat.sqrt k + 1 := by
  have hs : 0 < Nat.sqrt k := by linarith [three_le_sqrt_of_gt_nine hk]
  rw [spineRingCount_of_gt_nine hk, show k + Nat.sqrt k - 1 = (k - 1) + Nat.sqrt k by omega,
    Nat.add_div_right _ hs]

lemma nine_lt_of_spineRingCount_pos {k : ℕ} (h : 0 < spineRingCount k) : 9 < k := by
  by_contra hle; have := spineRingCount_of_le_nine (k := k) (by omega); omega

/-- For $k > 9$, the inner ring has at least $4$ vertices (`spineRingCount k ≥ 4`). -/
theorem four_le_spineRingCount {k : ℕ} (hk : 9 < k) : 4 ≤ spineRingCount k := by
  rw [spineRingCount_eq_div_add_one hk]; have hs3 := three_le_sqrt_of_gt_nine hk
  refine Nat.succ_le_succ ((Nat.le_div_iff_mul_le (by omega)).mpr ?_)
  by_cases hs4 : 4 ≤ Nat.sqrt k
  · have hsq : Nat.sqrt k * Nat.sqrt k ≤ k := Nat.sqrt_le k
    have hmul : 3 * Nat.sqrt k + 1 ≤ k := by nlinarith
    omega
  · omega

@[simp] lemma spineRingCount_pos_iff {k : ℕ} : 0 < spineRingCount k ↔ 9 < k :=
  ⟨nine_lt_of_spineRingCount_pos, fun hk ↦ by linarith [four_le_spineRingCount hk]⟩

/-- **Repaired annulus sector bounds (`retriangulate.tex`, line 38)**:
for $k > 9$, $(m_F - 1)(d_F - 1) < k \le m_F (d_F - 1)$. -/
theorem annulus_bounds_of_gt_nine {k : ℕ} (hk : 9 < k) :
    (spineRingCount k - 1) * (spineDegreeParam k - 1) < k ∧
      k ≤ spineRingCount k * (spineDegreeParam k - 1) := by
  rw [spineRingCount_eq_div_add_one hk]
  have hs : 0 < Nat.sqrt k := by linarith [three_le_sqrt_of_gt_nine hk]
  rw [show spineDegreeParam k - 1 = Nat.sqrt k by rw [spineDegreeParam_def]; omega,
    Nat.add_sub_cancel]
  refine ⟨by have := Nat.div_mul_le_self (k - 1) (Nat.sqrt k); omega, ?_⟩
  have hdiv : (k - 1) / Nat.sqrt k * Nat.sqrt k + (k - 1) % Nat.sqrt k = k - 1 := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod (k - 1) (Nat.sqrt k)
  have hmod := Nat.mod_lt (k - 1) hs; rw [add_one_mul]; omega

/-- Sharp upper bound $m_F \le \lfloor\sqrt{k}\rfloor + 2$ for $k > 9$ (attained at $k = 15$). -/
theorem spineRingCount_le_sqrt_add_two {k : ℕ} (hk : 9 < k) :
    spineRingCount k ≤ Nat.sqrt k + 2 := by
  rw [spineRingCount_eq_div_add_one hk]
  have hs : 0 < Nat.sqrt k := by linarith [three_le_sqrt_of_gt_nine hk]
  have hsq : k < (Nat.sqrt k + 1) * (Nat.sqrt k + 1) := Nat.lt_succ_sqrt k
  have hring : (Nat.sqrt k + 1) * (Nat.sqrt k + 1) = (Nat.sqrt k + 2) * Nat.sqrt k + 1 := by ring
  have hlt := (Nat.div_lt_iff_lt_mul hs).mpr (show k - 1 < (Nat.sqrt k + 2) * Nat.sqrt k by omega)
  omega

/-- Uniform upper bound $m_F \le \lfloor\sqrt{k}\rfloor + 2$ for all $k \in \mathbb{N}$. -/
theorem spineRingCount_le_sqrt_add_two_all (k : ℕ) : spineRingCount k ≤ Nat.sqrt k + 2 := by
  by_cases hk : k ≤ 9; · simp [hk]
  exact spineRingCount_le_sqrt_add_two (Nat.lt_of_not_ge hk)

/-- For all $k \in \mathbb{N}$, $m_F \le \lfloor\sqrt{k}\rfloor + 4$. -/
theorem spineRingCount_le_paperRingParam (k : ℕ) : spineRingCount k ≤ paperRingParam k := by
  rw [paperRingParam_def]; have := spineRingCount_le_sqrt_add_two_all k; omega

/-- The single-face valence bound $\max\{d_F + 3, m_F, 9\}$ of Lemma 9 is
at most `discreteRadicalStep k` $= \max\{\lfloor\sqrt{k}\rfloor + 4, 9\}$. -/
theorem max_spineDegreeParam_spineRingCount_le_discreteRadicalStep (k : ℕ) :
    max (spineDegreeParam k + 3) (max (spineRingCount k) 9) ≤ discreteRadicalStep k := by
  have hring := spineRingCount_le_paperRingParam k
  rw [spineDegreeParam_def, discreteRadicalStep_def]; rw [paperRingParam_def] at hring; omega

/-! ### 2. Vertices, Oriented Triangles, and Sector Indexing -/

/-- Vertices of the triangulated $k$-gon spine $2$-face $F$ (`retriangulate.tex`, lines 37–39). -/
inductive SpineFaceVert (k : ℕ) : Type
  | bdry (i : Fin k) | ring (l : Fin (spineRingCount k)) | center
  deriving DecidableEq

/-- Canonical sum equivalence for `SpineFaceVert k`. -/
def spineFaceVertEquiv (k : ℕ) :
    SpineFaceVert k ≃ (Fin k ⊕ Fin (spineRingCount k)) ⊕ Unit where
  toFun | .bdry i => .inl (.inl i) | .ring l => .inl (.inr l) | .center => .inr ()
  invFun | .inl (.inl i) => .bdry i | .inl (.inr l) => .ring l | .inr () => .center
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (i | l) | ⟨⟩ <;> rfl

instance instFintypeSpineFaceVert (k : ℕ) : Fintype (SpineFaceVert k) :=
  Fintype.ofEquiv _ (spineFaceVertEquiv k).symm

/-- Total number of vertices $k + m_F + 1$ in the triangulated $k$-gon spine $2$-face. -/
@[simp] theorem card_spineFaceVert (k : ℕ) :
    Fintype.card (SpineFaceVert k) = k + spineRingCount k + 1 := by
  rw [Fintype.card_congr (spineFaceVertEquiv k)]; simp

/-- Triangles of the triangulated $k$-gon spine $2$-face $F$ (`retriangulate.tex`, lines 37–39). -/
inductive SpineFaceTri (k : ℕ) : Type
  | bdryTri (i : Fin k) | transTri (l : Fin (spineRingCount k))
  | wheelTri (l : Fin (spineRingCount k))
  deriving DecidableEq

/-- Canonical sum equivalence for `SpineFaceTri k`. -/
def spineFaceTriEquiv (k : ℕ) :
    SpineFaceTri k ≃ Fin k ⊕ (Fin (spineRingCount k) ⊕ Fin (spineRingCount k)) where
  toFun | .bdryTri i => .inl i | .transTri l => .inr (.inl l) | .wheelTri l => .inr (.inr l)
  invFun | .inl i => .bdryTri i | .inr (.inl l) => .transTri l | .inr (.inr l) => .wheelTri l
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with i | (l | l) <;> rfl

instance instFintypeSpineFaceTri (k : ℕ) : Fintype (SpineFaceTri k) :=
  Fintype.ofEquiv _ (spineFaceTriEquiv k).symm

/-- **Triangle count in Proposition 7 (`\label{prop:maxdeg}`, `retriangulate.tex` line 43)**:
the triangulation of $F$ consists of $k + 2 m_F$ triangles. -/
@[simp] theorem card_spineFaceTri (k : ℕ) :
    Fintype.card (SpineFaceTri k) = k + 2 * spineRingCount k := by
  rw [Fintype.card_congr (spineFaceTriEquiv k)]; simp [two_mul]

/-- Cyclic successor `(i + 1) mod n` on `Fin n`. -/
def spineNextFin {n : ℕ} (i : Fin n) : Fin n := ⟨(i.1 + 1) % n, Nat.mod_lt _ i.pos⟩
/-- Cyclic predecessor `(i + n - 1) mod n` on `Fin n`. -/
def spinePrevFin {n : ℕ} (i : Fin n) : Fin n := ⟨(i.1 + n - 1) % n, Nat.mod_lt _ i.pos⟩

lemma val_spineNextFin {n : ℕ} (i : Fin n) : (spineNextFin i).1 = (i.1 + 1) % n := by rfl
lemma val_spinePrevFin {n : ℕ} (i : Fin n) : (spinePrevFin i).1 = (i.1 + n - 1) % n := by rfl
lemma val_spineNextFin_of_lt {n : ℕ} {i : Fin n} (h : i.1 + 1 < n) :
    (spineNextFin i).1 = i.1 + 1 := Nat.mod_eq_of_lt h
lemma val_spineNextFin_of_eq {n : ℕ} {i : Fin n} (h : i.1 + 1 = n) :
    (spineNextFin i).1 = 0 := by simp [spineNextFin, h]
lemma val_spinePrevFin_of_pos {n : ℕ} {i : Fin n} (h : 0 < i.1) :
    (spinePrevFin i).1 = i.1 - 1 := by
  rw [val_spinePrevFin, show i.1 + n - 1 = (i.1 - 1) + n by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]
lemma val_spinePrevFin_of_zero {n : ℕ} {i : Fin n} (h : i.1 = 0) :
    (spinePrevFin i).1 = n - 1 := by
  rw [val_spinePrevFin, show i.1 + n - 1 = n - 1 by omega,
    Nat.mod_eq_of_lt (by have := i.pos; omega)]

@[simp] lemma spinePrevFin_spineNextFin {n : ℕ} (i : Fin n) :
    spinePrevFin (spineNextFin i) = i := by
  ext; by_cases h : i.1 + 1 < n
  · rw [val_spinePrevFin_of_pos (by rw [val_spineNextFin_of_lt h]; omega),
      val_spineNextFin_of_lt h]; omega
  · rw [val_spinePrevFin_of_zero (val_spineNextFin_of_eq (by omega))]; omega

@[simp] lemma spineNextFin_spinePrevFin {n : ℕ} (i : Fin n) :
    spineNextFin (spinePrevFin i) = i := by
  ext; by_cases h : 0 < i.1
  · rw [val_spineNextFin_of_lt (by rw [val_spinePrevFin_of_pos h]; omega),
      val_spinePrevFin_of_pos h]; omega
  · have hz : i.1 = 0 := by omega
    rw [val_spineNextFin_of_eq (by rw [val_spinePrevFin_of_zero hz]; have := i.pos; omega), hz]

@[simp] lemma spineNextFin_fin3_zero : spineNextFin (0 : Fin 3) = 1 := by rfl
@[simp] lemma spineNextFin_fin3_one : spineNextFin (1 : Fin 3) = 2 := by rfl
@[simp] lemma spineNextFin_fin3_two : spineNextFin (2 : Fin 3) = 0 := by rfl
@[simp] lemma spinePrevFin_fin3_zero : spinePrevFin (0 : Fin 3) = 2 := by rfl
@[simp] lemma spinePrevFin_fin3_one : spinePrevFin (1 : Fin 3) = 0 := by rfl
@[simp] lemma spinePrevFin_fin3_two : spinePrevFin (2 : Fin 3) = 1 := by rfl

lemma spineNextFin_injective {n : ℕ} : Function.Injective (spineNextFin (n := n)) :=
  Function.LeftInverse.injective spinePrevFin_spineNextFin
lemma spinePrevFin_injective {n : ℕ} : Function.Injective (spinePrevFin (n := n)) :=
  Function.LeftInverse.injective spineNextFin_spinePrevFin
lemma spineNextFin_eq_iff {n : ℕ} (i j : Fin n) : spineNextFin i = j ↔ i = spinePrevFin j :=
  ⟨fun h ↦ by rw [← h, spinePrevFin_spineNextFin], fun h ↦ by rw [h, spineNextFin_spinePrevFin]⟩

lemma spineNextFin_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : spineNextFin i ≠ i := by
  intro h; have hv := congrArg Fin.val h; by_cases hlt : i.1 + 1 < n
  · rw [val_spineNextFin_of_lt hlt] at hv; omega
  · rw [val_spineNextFin_of_eq (by omega)] at hv; omega

lemma spinePrevFin_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : spinePrevFin i ≠ i := fun h ↦
  spineNextFin_ne_self hn (spinePrevFin i) (by rw [spineNextFin_spinePrevFin, h])

lemma spineNextFin_ne_spinePrevFin {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    spineNextFin i ≠ spinePrevFin i := by
  intro h; have hv := congrArg Fin.val h; by_cases h0 : i.1 = 0
  · rw [val_spineNextFin_of_lt (by omega), val_spinePrevFin_of_zero h0, h0] at hv; omega
  · by_cases hlt : i.1 + 1 < n
    · rw [val_spineNextFin_of_lt hlt, val_spinePrevFin_of_pos (by omega)] at hv; omega
    · rw [val_spineNextFin_of_eq (by omega), val_spinePrevFin_of_pos (by omega)] at hv; omega

/-- Sector index $\lfloor i / \lfloor\sqrt{k}\rfloor \rfloor \in \{0, \ldots, m_F - 1\}$ assigned to
boundary edge $\{u_i, u_{i+1}\}$ for $k > 9$ (`retriangulate.tex`, line 38). -/
def spineSectorOf {k : ℕ} (hk : 9 < k) (i : Fin k) : Fin (spineRingCount k) :=
  ⟨i.1 / Nat.sqrt k, by
    rw [spineRingCount_eq_div_add_one hk]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))⟩
@[simp] lemma val_spineSectorOf {k : ℕ} (hk : 9 < k) (i : Fin k) :
    (spineSectorOf hk i).1 = i.1 / Nat.sqrt k := by rfl

/-- Right boundary endpoint $u_{(\ell + 1)(d_F - 1)}$ (for $\ell + 1 < m_F$) or $u_0$ (for
$\ell = m_F - 1$) of sector $\ell$ (`retriangulate.tex`, lines 38 and 109). -/
def spineTransBdryIdx {k : ℕ} (hk : 9 < k) (l : Fin (spineRingCount k)) : Fin k :=
  if hl : l.1 + 1 < spineRingCount k then
    ⟨(l.1 + 1) * Nat.sqrt k, by
      have hb := (annulus_bounds_of_gt_nine hk).1
      rw [show spineDegreeParam k - 1 = Nat.sqrt k by rw [spineDegreeParam_def]; omega] at hb
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hb⟩
  else ⟨0, by omega⟩

lemma val_spineTransBdryIdx_of_lt {k : ℕ} (hk : 9 < k) {l : Fin (spineRingCount k)}
    (hl : l.1 + 1 < spineRingCount k) :
    (spineTransBdryIdx hk l).1 = (l.1 + 1) * Nat.sqrt k := by simp [spineTransBdryIdx, hl]
lemma val_spineTransBdryIdx_of_not_lt {k : ℕ} (hk : 9 < k) {l : Fin (spineRingCount k)}
    (hl : ¬ l.1 + 1 < spineRingCount k) :
    (spineTransBdryIdx hk l).1 = 0 := by simp [spineTransBdryIdx, hl]

private lemma div_eq_iff_bounds {a s q : ℕ} (hs : 0 < s) :
    a / s = q ↔ q * s ≤ a ∧ a < (q + 1) * s := by
  rw [← Nat.le_div_iff_mul_le hs, ← Nat.div_lt_iff_lt_mul hs]; omega

lemma spineSectorOf_spineTransBdryIdx {k : ℕ} (hk : 9 < k) (l : Fin (spineRingCount k)) :
    spineSectorOf hk (spineTransBdryIdx hk l) = spineNextFin l := by
  have hs : 0 < Nat.sqrt k := by linarith [three_le_sqrt_of_gt_nine hk]
  ext; by_cases hl : l.1 + 1 < spineRingCount k
  · rw [val_spineSectorOf, val_spineTransBdryIdx_of_lt hk hl, Nat.mul_div_cancel _ hs,
      val_spineNextFin_of_lt hl]
  · rw [val_spineSectorOf, val_spineTransBdryIdx_of_not_lt hk hl, Nat.zero_div,
      val_spineNextFin_of_eq (by omega)]

lemma spineSectorOf_prev_spineTransBdryIdx {k : ℕ} (hk : 9 < k) (l : Fin (spineRingCount k)) :
    spineSectorOf hk (spinePrevFin (spineTransBdryIdx hk l)) = l := by
  have hs3 : 3 ≤ Nat.sqrt k := three_le_sqrt_of_gt_nine hk
  ext; rw [val_spineSectorOf]; by_cases hl : l.1 + 1 < spineRingCount k
  · have hval := val_spineTransBdryIdx_of_lt hk hl; have hadd := add_one_mul l.1 (Nat.sqrt k)
    rw [val_spinePrevFin_of_pos (by omega), hval, (div_eq_iff_bounds (by omega)).mpr]; omega
  · rw [val_spinePrevFin_of_zero (val_spineTransBdryIdx_of_not_lt hk hl)]
    have hm := spineRingCount_eq_div_add_one hk; omega

lemma spineTransBdryIdx_injective {k : ℕ} (hk : 9 < k) :
    Function.Injective (spineTransBdryIdx hk) := fun l₁ l₂ h ↦ by
  simpa using congrArg (spineSectorOf hk ∘ spinePrevFin) h |>.trans
    (spineSectorOf_prev_spineTransBdryIdx hk l₂) |>.symm.trans
    (spineSectorOf_prev_spineTransBdryIdx hk l₁) |>.symm

lemma spineSectorOf_next_of_ne_transBdryIdx {k : ℕ} (hk : 9 < k) (i : Fin k)
    (hne : spineNextFin i ≠ spineTransBdryIdx hk (spineSectorOf hk i)) :
    spineSectorOf hk (spineNextFin i) = spineSectorOf hk i := by
  have hs : 0 < Nat.sqrt k := by linarith [three_le_sqrt_of_gt_nine hk]
  let l := spineSectorOf hk i
  rcases (div_eq_iff_bounds hs).mp (rfl : i.1 / Nat.sqrt k = l.1) with ⟨hlow, hhigh⟩
  by_cases hlast : i.1 + 1 = k
  · refine absurd (Fin.ext ?_) hne
    have hm := spineRingCount_eq_div_add_one hk
    have hl_eq : l.1 = (k - 1) / Nat.sqrt k := by change i.1 / _ = _; rw [show i.1 = k - 1 by omega]
    rw [val_spineNextFin_of_eq hlast, val_spineTransBdryIdx_of_not_lt hk (by omega)]
  · have hlt_k : i.1 + 1 < k := by omega
    have hne_mul : i.1 + 1 ≠ (l.1 + 1) * Nat.sqrt k := fun heq ↦ hne <| Fin.ext <| by
      have hl_lt : l.1 + 1 < spineRingCount k := by
        by_contra hge; have hb := (annulus_bounds_of_gt_nine hk).2
        rw [show spineDegreeParam k - 1 = Nat.sqrt k by rw [spineDegreeParam_def]; omega,
          ← show l.1 + 1 = spineRingCount k by omega, ← heq] at hb; omega
      rw [val_spineNextFin_of_lt hlt_k, val_spineTransBdryIdx_of_lt hk hl_lt, heq]
    ext; rw [val_spineSectorOf, val_spineNextFin_of_lt hlt_k, val_spineSectorOf]
    have hl_eq : l.1 = i.1 / Nat.sqrt k := rfl
    rw [hl_eq] at hne_mul
    refine (div_eq_iff_bounds hs).mpr ⟨by omega, by omega⟩

private lemma fin3_cases (c : Fin 3) : c = 0 ∨ c = 1 ∨ c = 2 := by
  rcases c with ⟨_ | _ | _ | _, _⟩ <;> simp; omega
private def fin3Vec {α : Type*} (a b c : α) : Fin 3 → α
  | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨_ + 3, h⟩ => absurd h (by omega)

/-- Oriented vertex triple `(Fin 3 → SpineFaceVert k)` of each triangle in the spine $2$-face $F$
(`retriangulate.tex`, lines 37–39 and Figure 2). -/
def SpineFaceTri.verts {k : ℕ} : SpineFaceTri k → Fin 3 → SpineFaceVert k
  | .bdryTri i => fin3Vec
      (if hk : k ≤ 9 then .center else .ring (spineSectorOf (Nat.lt_of_not_ge hk) i))
      (.bdry i) (.bdry (spineNextFin i))
  | .transTri l => fin3Vec (.ring l)
      (.bdry (spineTransBdryIdx (nine_lt_of_spineRingCount_pos l.pos) l)) (.ring (spineNextFin l))
  | .wheelTri l => fin3Vec .center (.ring l) (.ring (spineNextFin l))

@[simp] theorem SpineFaceTri.verts_bdryTri_zero {k : ℕ} (i : Fin k) :
    (SpineFaceTri.bdryTri i).verts 0 =
      if hk : k ≤ 9 then .center else .ring (spineSectorOf (Nat.lt_of_not_ge hk) i) := by rfl
@[simp] theorem SpineFaceTri.verts_bdryTri_one {k : ℕ} (i : Fin k) :
    (SpineFaceTri.bdryTri i).verts 1 = .bdry i := by rfl
@[simp] theorem SpineFaceTri.verts_bdryTri_two {k : ℕ} (i : Fin k) :
    (SpineFaceTri.bdryTri i).verts 2 = .bdry (spineNextFin i) := by rfl
@[simp] theorem SpineFaceTri.verts_transTri_zero {k : ℕ} (l : Fin (spineRingCount k)) :
    (SpineFaceTri.transTri l).verts 0 = .ring l := by rfl
@[simp] theorem SpineFaceTri.verts_transTri_one {k : ℕ} (l : Fin (spineRingCount k)) :
    (SpineFaceTri.transTri l).verts 1 =
      .bdry (spineTransBdryIdx (nine_lt_of_spineRingCount_pos l.pos) l) := by rfl
@[simp] theorem SpineFaceTri.verts_transTri_two {k : ℕ} (l : Fin (spineRingCount k)) :
    (SpineFaceTri.transTri l).verts 2 = .ring (spineNextFin l) := by rfl
@[simp] theorem SpineFaceTri.verts_wheelTri_zero {k : ℕ} (l : Fin (spineRingCount k)) :
    (SpineFaceTri.wheelTri l).verts 0 = .center := by rfl
@[simp] theorem SpineFaceTri.verts_wheelTri_one {k : ℕ} (l : Fin (spineRingCount k)) :
    (SpineFaceTri.wheelTri l).verts 1 = .ring l := by rfl
@[simp] theorem SpineFaceTri.verts_wheelTri_two {k : ℕ} (l : Fin (spineRingCount k)) :
    (SpineFaceTri.wheelTri l).verts 2 = .ring (spineNextFin l) := by rfl

theorem SpineFaceTri.verts_bdryTri_zero_of_le_nine {k : ℕ} (hk : k ≤ 9) (i : Fin k) :
    (SpineFaceTri.bdryTri i).verts 0 = .center := by simp [hk]
theorem SpineFaceTri.verts_bdryTri_zero_of_gt_nine {k : ℕ} (hk : 9 < k) (i : Fin k) :
    (SpineFaceTri.bdryTri i).verts 0 = .ring (spineSectorOf hk i) := by
  simp only [verts_bdryTri_zero, show ¬ k ≤ 9 by omega, ↓reduceDIte]

private lemma mem_range_fin3Vec {α : Type*} {a b c x : α} :
    x ∈ Set.range (fin3Vec a b c) ↔ x = a ∨ x = b ∨ x = c :=
  ⟨by rintro ⟨i, rfl⟩; rcases fin3_cases i with rfl | rfl | rfl <;> simp [fin3Vec],
   by rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]⟩

theorem SpineFaceTri.mem_range_verts_bdryTri {k : ℕ} (i : Fin k) (v : SpineFaceVert k) :
    v ∈ Set.range (SpineFaceTri.bdryTri i).verts ↔
      v = (if hk : k ≤ 9 then .center else .ring (spineSectorOf (Nat.lt_of_not_ge hk) i)) ∨
        v = .bdry i ∨ v = .bdry (spineNextFin i) := mem_range_fin3Vec
theorem SpineFaceTri.mem_range_verts_transTri {k : ℕ} (l : Fin (spineRingCount k))
    (v : SpineFaceVert k) :
    v ∈ Set.range (SpineFaceTri.transTri l).verts ↔
      v = .ring l ∨ v = .bdry (spineTransBdryIdx (nine_lt_of_spineRingCount_pos l.pos) l) ∨
        v = .ring (spineNextFin l) := mem_range_fin3Vec
theorem SpineFaceTri.mem_range_verts_wheelTri {k : ℕ} (l : Fin (spineRingCount k))
    (v : SpineFaceVert k) :
    v ∈ Set.range (SpineFaceTri.wheelTri l).verts ↔
      v = .center ∨ v = .ring l ∨ v = .ring (spineNextFin l) := mem_range_fin3Vec

/-- When $k \ge 2$, the three vertices of every triangle in `SpineFaceTri k` are pairwise
distinct. -/
theorem SpineFaceTri.verts_injective {k : ℕ} (hk : 2 ≤ k) (t : SpineFaceTri k) :
    Function.Injective t.verts := by
  intro c₁ c₂ heq
  suffices hne : ∀ a b : Fin 3, a < b → t.verts a ≠ t.verts b by
    rcases lt_trichotomy c₁ c₂ with hlt | rfl | hgt
    · exact absurd heq (hne c₁ c₂ hlt)
    · rfl
    · exact absurd heq.symm (hne c₂ c₁ hgt)
  intro a b hlt hab
  have hring_ne : ∀ l : Fin (spineRingCount k), spineNextFin l ≠ l := fun l ↦
    spineNextFin_ne_self
      (by linarith [four_le_spineRingCount (nine_lt_of_spineRingCount_pos l.pos)]) l
  have hcases : (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) := by
    revert hlt; rcases fin3_cases a with rfl | rfl | rfl <;>
      rcases fin3_cases b with rfl | rfl | rfl <;> decide
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · cases t with
    | bdryTri _ => simp only [verts_bdryTri_zero, verts_bdryTri_one] at hab; split_ifs at hab
    | _ => simp at hab
  · cases t with
    | bdryTri _ => simp only [verts_bdryTri_zero, verts_bdryTri_two] at hab; split_ifs at hab
    | transTri l => exact hring_ne l (by simpa using hab.symm)
    | wheelTri _ => simp at hab
  · cases t with
    | bdryTri i => exact spineNextFin_ne_self hk i (by simpa using hab.symm)
    | transTri _ => simp at hab
    | wheelTri l => exact hring_ne l (by simpa using hab.symm)

/-! ### 3. Explicit Interior-Side Pairing Involution and Vertex-Corner Link Orbits -/

/-- Side `(t, s)` is a boundary side of $F$ iff `t = .bdryTri i` and `s = 0`. -/
def IsBdrySide {k : ℕ} (t : SpineFaceTri k) (s : Fin 3) : Prop :=
  ∃ i : Fin k, t = .bdryTri i ∧ s = 0
lemma isBdrySide_def {k : ℕ} (t : SpineFaceTri k) (s : Fin 3) :
    IsBdrySide t s ↔ ∃ i : Fin k, t = .bdryTri i ∧ s = 0 := Iff.rfl

@[simp] lemma isBdrySide_bdryTri_iff {k : ℕ} (i : Fin k) (s : Fin 3) :
    IsBdrySide (.bdryTri i) s ↔ s = 0 := by simp [IsBdrySide]
@[simp] lemma not_isBdrySide_transTri {k : ℕ} (l : Fin (spineRingCount k)) (s : Fin 3) :
    ¬ IsBdrySide (.transTri l) s := by rintro ⟨_, h, _⟩; cases h
@[simp] lemma not_isBdrySide_wheelTri {k : ℕ} (l : Fin (spineRingCount k)) (s : Fin 3) :
    ¬ IsBdrySide (.wheelTri l) s := by rintro ⟨_, h, _⟩; cases h

instance instDecidableIsBdrySide {k : ℕ} (t : SpineFaceTri k) (s : Fin 3) :
    Decidable (IsBdrySide t s) :=
  match t with
  | .bdryTri _ => decidable_of_iff (s = 0) (isBdrySide_bdryTri_iff _ s).symm
  | .transTri l => isFalse (not_isBdrySide_transTri l s)
  | .wheelTri l => isFalse (not_isBdrySide_wheelTri l s)

/-- Interior triangle sides `(t, s)` of the triangulated $k$-gon spine $2$-face $F$. -/
abbrev SpineFaceInteriorSide (k : ℕ) : Type :=
  {p : SpineFaceTri k × Fin 3 // ¬ IsBdrySide p.1 p.2}

private def interiorSidePartnerFun {k : ℕ} : SpineFaceInteriorSide k → SpineFaceInteriorSide k
  | ⟨(.bdryTri i, ⟨0, _⟩), hx⟩ => absurd ⟨i, rfl, rfl⟩ hx
  | ⟨(.bdryTri i, ⟨1, _⟩), _⟩ =>
    if hk : k ≤ 9 then ⟨(.bdryTri (spineNextFin i), 2), by simp⟩
    else
      let hk' := Nat.lt_of_not_ge hk; let l := spineSectorOf hk' i
      if spineNextFin i = spineTransBdryIdx hk' l then ⟨(.transTri l, 2), by simp⟩
      else ⟨(.bdryTri (spineNextFin i), 2), by simp⟩
  | ⟨(.bdryTri j, ⟨2, _⟩), _⟩ =>
    if hk : k ≤ 9 then ⟨(.bdryTri (spinePrevFin j), 1), by simp⟩
    else
      let hk' := Nat.lt_of_not_ge hk; let l₀ := spineSectorOf hk' (spinePrevFin j)
      if j = spineTransBdryIdx hk' l₀ then ⟨(.transTri l₀, 0), by simp⟩
      else ⟨(.bdryTri (spinePrevFin j), 1), by simp⟩
  | ⟨(.bdryTri _, ⟨_ + 3, h3⟩), _⟩ => absurd h3 (by omega)
  | ⟨(.transTri l, ⟨0, _⟩), _⟩ =>
    ⟨(.bdryTri (spineTransBdryIdx (nine_lt_of_spineRingCount_pos l.pos) l), 2), by simp⟩
  | ⟨(.transTri l, ⟨1, _⟩), _⟩ => ⟨(.wheelTri l, 0), by simp⟩
  | ⟨(.transTri l, ⟨2, _⟩), _⟩ =>
    ⟨(.bdryTri (spinePrevFin (spineTransBdryIdx (nine_lt_of_spineRingCount_pos l.pos) l)), 1),
      by simp⟩
  | ⟨(.transTri _, ⟨_ + 3, h3⟩), _⟩ => absurd h3 (by omega)
  | ⟨(.wheelTri l, ⟨0, _⟩), _⟩ => ⟨(.transTri l, 1), by simp⟩
  | ⟨(.wheelTri l, ⟨1, _⟩), _⟩ => ⟨(.wheelTri (spineNextFin l), 2), by simp⟩
  | ⟨(.wheelTri l, ⟨2, _⟩), _⟩ => ⟨(.wheelTri (spinePrevFin l), 1), by simp⟩
  | ⟨(.wheelTri _, ⟨_ + 3, h3⟩), _⟩ => absurd h3 (by omega)

private lemma interiorSidePartnerFun_involutive {k : ℕ} :
    Function.Involutive (interiorSidePartnerFun (k := k)) := by
  rintro ⟨⟨t, c⟩, hx⟩
  rcases fin3_cases c with rfl | rfl | rfl
  · cases t with
    | bdryTri i => exact absurd ⟨i, rfl, rfl⟩ hx
    | transTri l =>
      have hk9 : ¬ k ≤ 9 := by have := nine_lt_of_spineRingCount_pos l.pos; omega
      ext1; dsimp only [interiorSidePartnerFun]
      simp only [hk9, ↓reduceDIte, spineSectorOf_prev_spineTransBdryIdx, ↓reduceIte]
    | wheelTri _ => rfl
  · cases t with
    | bdryTri i =>
      ext1; by_cases hk : k ≤ 9
      · dsimp only [interiorSidePartnerFun]; simp [hk]
      · have hk' : 9 < k := Nat.lt_of_not_ge hk
        by_cases htr : spineNextFin i = spineTransBdryIdx hk' (spineSectorOf hk' i)
        · dsimp only [interiorSidePartnerFun]; simp only [hk, ↓reduceDIte, htr, ↓reduceIte]
          exact Prod.ext (congrArg SpineFaceTri.bdryTri
            (by rw [← htr, spinePrevFin_spineNextFin])) rfl
        · dsimp only [interiorSidePartnerFun]
          simp only [hk, ↓reduceDIte, htr, ↓reduceIte, spinePrevFin_spineNextFin]
    | transTri _ => rfl
    | wheelTri _ => ext1; dsimp only [interiorSidePartnerFun]; simp
  · cases t with
    | bdryTri j =>
      ext1; by_cases hk : k ≤ 9
      · dsimp only [interiorSidePartnerFun]; simp [hk]
      · have hk' : 9 < k := Nat.lt_of_not_ge hk
        by_cases htr : j = spineTransBdryIdx hk' (spineSectorOf hk' (spinePrevFin j))
        · have h1 : interiorSidePartnerFun ⟨(.bdryTri j, 2), hx⟩ =
              ⟨(.transTri (spineSectorOf hk' (spinePrevFin j)), 0), by simp⟩ := by
            ext1; dsimp only [interiorSidePartnerFun]; simp only [hk, ↓reduceDIte]
            split_ifs with h'; · rfl
            exact absurd htr h'
          rw [h1]; dsimp only [interiorSidePartnerFun]
          exact Prod.ext (congrArg SpineFaceTri.bdryTri htr.symm) rfl
        · have h1 : interiorSidePartnerFun ⟨(.bdryTri j, 2), hx⟩ =
              ⟨(.bdryTri (spinePrevFin j), 1), by simp⟩ := by
            ext1; dsimp only [interiorSidePartnerFun]; simp only [hk, ↓reduceDIte]
            split_ifs with h'; · exact absurd h' htr
            rfl
          rw [h1]; dsimp only [interiorSidePartnerFun]
          simp only [hk, ↓reduceDIte, spineNextFin_spinePrevFin]
          split_ifs with h'; · exact absurd h' htr
          rfl
    | transTri l =>
      have hk9 : ¬ k ≤ 9 := by have := nine_lt_of_spineRingCount_pos l.pos; omega
      ext1; dsimp only [interiorSidePartnerFun]
      simp only [hk9, ↓reduceDIte, spineSectorOf_prev_spineTransBdryIdx,
        spineNextFin_spinePrevFin, ↓reduceIte]
    | wheelTri _ => ext1; dsimp only [interiorSidePartnerFun]; simp

/-- **Explicit interior-side pairing equivalence (`retriangulate.tex`, lines 37–39)**. -/
def interiorSidePartner {k : ℕ} : SpineFaceInteriorSide k ≃ SpineFaceInteriorSide k :=
  interiorSidePartnerFun_involutive.toPerm

/-- `interiorSidePartner` is an involution on `SpineFaceInteriorSide k`. -/
theorem interiorSidePartner_involutive {k : ℕ} :
    Function.Involutive (interiorSidePartner (k := k)) := interiorSidePartnerFun_involutive

@[simp] theorem interiorSidePartner_apply_apply {k : ℕ} (x : SpineFaceInteriorSide k) :
    interiorSidePartner (interiorSidePartner x) = x := interiorSidePartner_involutive x
@[simp] theorem interiorSidePartner_symm {k : ℕ} :
    (interiorSidePartner (k := k)).symm = interiorSidePartner := by rfl

theorem interiorSidePartner_val_bdryTri_one_of_le_nine {k : ℕ} (hk : k ≤ 9) (i : Fin k)
    (hx : ¬ IsBdrySide (.bdryTri i) 1) :
    (interiorSidePartner ⟨(.bdryTri i, 1), hx⟩).1 = (.bdryTri (spineNextFin i), 2) := by
  change (interiorSidePartnerFun ⟨(.bdryTri i, 1), hx⟩).1 = _
  dsimp only [interiorSidePartnerFun]; simp only [hk, ↓reduceDIte]

theorem interiorSidePartner_val_bdryTri_one_of_gt_nine {k : ℕ} (hk : 9 < k) (i : Fin k)
    (hx : ¬ IsBdrySide (.bdryTri i) 1) :
    (interiorSidePartner ⟨(.bdryTri i, 1), hx⟩).1 =
      if spineNextFin i = spineTransBdryIdx hk (spineSectorOf hk i) then
        (.transTri (spineSectorOf hk i), 2)
      else (.bdryTri (spineNextFin i), 2) := by
  change (interiorSidePartnerFun ⟨(.bdryTri i, 1), hx⟩).1 = _
  dsimp only [interiorSidePartnerFun]; simp only [show ¬ k ≤ 9 by omega, ↓reduceDIte]
  split_ifs <;> rfl

theorem interiorSidePartner_val_bdryTri_two_of_le_nine {k : ℕ} (hk : k ≤ 9) (j : Fin k)
    (hx : ¬ IsBdrySide (.bdryTri j) 2) :
    (interiorSidePartner ⟨(.bdryTri j, 2), hx⟩).1 = (.bdryTri (spinePrevFin j), 1) := by
  change (interiorSidePartnerFun ⟨(.bdryTri j, 2), hx⟩).1 = _
  dsimp only [interiorSidePartnerFun]; simp only [hk, ↓reduceDIte]

theorem interiorSidePartner_val_bdryTri_two_of_gt_nine {k : ℕ} (hk : 9 < k) (j : Fin k)
    (hx : ¬ IsBdrySide (.bdryTri j) 2) :
    (interiorSidePartner ⟨(.bdryTri j, 2), hx⟩).1 =
      if j = spineTransBdryIdx hk (spineSectorOf hk (spinePrevFin j)) then
        (.transTri (spineSectorOf hk (spinePrevFin j)), 0)
      else (.bdryTri (spinePrevFin j), 1) := by
  change (interiorSidePartnerFun ⟨(.bdryTri j, 2), hx⟩).1 = _
  dsimp only [interiorSidePartnerFun]; simp only [show ¬ k ≤ 9 by omega, ↓reduceDIte]
  split_ifs <;> rfl

@[simp] theorem interiorSidePartner_val_transTri_zero {k : ℕ}
    (l : Fin (spineRingCount k)) (hx : ¬ IsBdrySide (.transTri l) 0) :
    (interiorSidePartner ⟨(.transTri l, 0), hx⟩).1 =
      (.bdryTri (spineTransBdryIdx (nine_lt_of_spineRingCount_pos l.pos) l), 2) := by rfl
@[simp] theorem interiorSidePartner_val_transTri_one {k : ℕ}
    (l : Fin (spineRingCount k)) (hx : ¬ IsBdrySide (.transTri l) 1) :
    (interiorSidePartner ⟨(.transTri l, 1), hx⟩).1 = (.wheelTri l, 0) := by rfl
@[simp] theorem interiorSidePartner_val_transTri_two {k : ℕ}
    (l : Fin (spineRingCount k)) (hx : ¬ IsBdrySide (.transTri l) 2) :
    (interiorSidePartner ⟨(.transTri l, 2), hx⟩).1 =
      (.bdryTri (spinePrevFin (spineTransBdryIdx (nine_lt_of_spineRingCount_pos l.pos) l)), 1) :=
  by rfl
@[simp] theorem interiorSidePartner_val_wheelTri_zero {k : ℕ}
    (l : Fin (spineRingCount k)) (hx : ¬ IsBdrySide (.wheelTri l) 0) :
    (interiorSidePartner ⟨(.wheelTri l, 0), hx⟩).1 = (.transTri l, 1) := by rfl
@[simp] theorem interiorSidePartner_val_wheelTri_one {k : ℕ}
    (l : Fin (spineRingCount k)) (hx : ¬ IsBdrySide (.wheelTri l) 1) :
    (interiorSidePartner ⟨(.wheelTri l, 1), hx⟩).1 = (.wheelTri (spineNextFin l), 2) := by rfl
@[simp] theorem interiorSidePartner_val_wheelTri_two {k : ℕ}
    (l : Fin (spineRingCount k)) (hx : ¬ IsBdrySide (.wheelTri l) 2) :
    (interiorSidePartner ⟨(.wheelTri l, 2), hx⟩).1 = (.wheelTri (spinePrevFin l), 1) := by rfl

/-- `interiorSidePartner` has no fixed points on `SpineFaceInteriorSide k`. -/
theorem interiorSidePartner_ne {k : ℕ} (x : SpineFaceInteriorSide k) :
    interiorSidePartner x ≠ x := by
  intro h; have hs : (interiorSidePartner x).1.2 = x.1.2 := congrArg (fun y ↦ y.1.2) h
  rcases x with ⟨⟨t, c⟩, hx⟩; dsimp only at hs
  rcases fin3_cases c with rfl | rfl | rfl
  · cases t with | bdryTri i => exact hx ⟨i, rfl, rfl⟩ | _ => simp at hs
  · cases t with
    | bdryTri i =>
      by_cases hk : k ≤ 9
      · rw [interiorSidePartner_val_bdryTri_one_of_le_nine hk] at hs; simp at hs
      · rw [interiorSidePartner_val_bdryTri_one_of_gt_nine (Nat.lt_of_not_ge hk)] at hs
        split_ifs at hs <;> simp at hs
    | _ => simp at hs
  · cases t with
    | bdryTri j =>
      by_cases hk : k ≤ 9
      · rw [interiorSidePartner_val_bdryTri_two_of_le_nine hk] at hs; simp at hs
      · rw [interiorSidePartner_val_bdryTri_two_of_gt_nine (Nat.lt_of_not_ge hk)] at hs
        split_ifs at hs <;> simp at hs
    | _ => simp at hs

/-- **Opposite-endpoint law for `interiorSidePartner`**:
paired interior sides induce opposite orientations on their shared interior edge. -/
theorem interiorSidePartner_verts {k : ℕ} (x : SpineFaceInteriorSide k) :
    (interiorSidePartner x).1.1.verts (spineNextFin (interiorSidePartner x).1.2) =
        x.1.1.verts (spinePrevFin x.1.2) ∧
      (interiorSidePartner x).1.1.verts (spinePrevFin (interiorSidePartner x).1.2) =
        x.1.1.verts (spineNextFin x.1.2) := by
  rcases x with ⟨⟨t, c⟩, hx⟩; rcases fin3_cases c with rfl | rfl | rfl
  · cases t with
    | bdryTri i => exact absurd ⟨i, rfl, rfl⟩ hx
    | transTri l =>
      simp [SpineFaceTri.verts_bdryTri_zero_of_gt_nine (nine_lt_of_spineRingCount_pos l.pos),
        spineSectorOf_spineTransBdryIdx]
    | wheelTri _ => simp
  · cases t with
    | bdryTri i =>
      by_cases hk : k ≤ 9
      · rw [interiorSidePartner_val_bdryTri_one_of_le_nine hk]; simp [hk]
      · have hk' : 9 < k := Nat.lt_of_not_ge hk
        rw [interiorSidePartner_val_bdryTri_one_of_gt_nine hk']; split_ifs with htr
        · simp [htr, SpineFaceTri.verts_bdryTri_zero_of_gt_nine hk']
        · simp [SpineFaceTri.verts_bdryTri_zero_of_gt_nine hk',
            spineSectorOf_next_of_ne_transBdryIdx hk' i htr]
    | _ => simp
  · cases t with
    | bdryTri j =>
      by_cases hk : k ≤ 9
      · rw [interiorSidePartner_val_bdryTri_two_of_le_nine hk]; simp [hk]
      · have hk' : 9 < k := Nat.lt_of_not_ge hk
        rw [interiorSidePartner_val_bdryTri_two_of_gt_nine hk']; split_ifs with htr
        · simp only [spineNextFin_fin3_zero, spinePrevFin_fin3_zero,
            SpineFaceTri.verts_transTri_one, SpineFaceTri.verts_transTri_two,
            spinePrevFin_fin3_two, spineNextFin_fin3_two, SpineFaceTri.verts_bdryTri_one,
            SpineFaceTri.verts_bdryTri_zero_of_gt_nine hk']
          refine ⟨congrArg SpineFaceVert.bdry htr.symm, ?_⟩
          rw [← spineSectorOf_spineTransBdryIdx hk' (spineSectorOf hk' (spinePrevFin j)), ← htr]
        · have hsec := spineSectorOf_next_of_ne_transBdryIdx hk' (spinePrevFin j) (by simpa)
          rw [spineNextFin_spinePrevFin] at hsec
          simp [SpineFaceTri.verts_bdryTri_zero_of_gt_nine hk', hsec]
    | transTri l =>
      simp [SpineFaceTri.verts_bdryTri_zero_of_gt_nine (nine_lt_of_spineRingCount_pos l.pos),
        spineSectorOf_prev_spineTransBdryIdx]
    | wheelTri _ => simp

/-- Triangle-corner pairs `(t, c)` incident to a given vertex `v : SpineFaceVert k`. -/
abbrev SpineFaceCornerAt {k : ℕ} (v : SpineFaceVert k) : Type :=
  {p : SpineFaceTri k × Fin 3 // p.1.verts p.2 = v}

/-- Step from corner `(t, c)` across interior side `spineNextFin c` to the adjacent corner. -/
def cornerStepNext {k : ℕ} (t : SpineFaceTri k) (c : Fin 3)
    (h : ¬ IsBdrySide t (spineNextFin c)) : SpineFaceTri k × Fin 3 :=
  let p := interiorSidePartner ⟨(t, spineNextFin c), h⟩; (p.1.1, spineNextFin p.1.2)

theorem cornerStepNext_def {k : ℕ} (t : SpineFaceTri k) (c : Fin 3)
    (h : ¬ IsBdrySide t (spineNextFin c)) :
    cornerStepNext t c h =
      ((interiorSidePartner ⟨(t, spineNextFin c), h⟩).1.1,
        spineNextFin (interiorSidePartner ⟨(t, spineNextFin c), h⟩).1.2) := by rfl

private lemma cornerStepNext_congr {k : ℕ} {p q : SpineFaceTri k × Fin 3} (hpq : p = q)
    (hp : ¬ IsBdrySide p.1 (spineNextFin p.2)) (hq : ¬ IsBdrySide q.1 (spineNextFin q.2)) :
    cornerStepNext p.1 p.2 hp = cornerStepNext q.1 q.2 hq := by subst hpq; rfl

/-- `cornerStepNext` preserves the vertex `t.verts c`. -/
theorem cornerStepNext_verts {k : ℕ} (t : SpineFaceTri k) (c : Fin 3)
    (h : ¬ IsBdrySide t (spineNextFin c)) :
    (cornerStepNext t c h).1.verts (cornerStepNext t c h).2 = t.verts c := by
  simpa [cornerStepNext] using (interiorSidePartner_verts ⟨(t, spineNextFin c), h⟩).1

private def cornerStepPrev {k : ℕ} (t : SpineFaceTri k) (c : Fin 3)
    (h : ¬ IsBdrySide t (spinePrevFin c)) : SpineFaceTri k × Fin 3 :=
  let p := interiorSidePartner ⟨(t, spinePrevFin c), h⟩; (p.1.1, spinePrevFin p.1.2)

private lemma cornerStepPrev_verts {k : ℕ} (t : SpineFaceTri k) (c : Fin 3)
    (h : ¬ IsBdrySide t (spinePrevFin c)) :
    (cornerStepPrev t c h).1.verts (cornerStepPrev t c h).2 = t.verts c := by
  simpa [cornerStepPrev] using (interiorSidePartner_verts ⟨(t, spinePrevFin c), h⟩).2

private lemma not_isBdrySide_of_verts_ne_bdry {k : ℕ} {t : SpineFaceTri k} {c : Fin 3}
    (hv : ∀ j : Fin k, t.verts c ≠ .bdry j) (s : Fin 3) (hs : s ≠ c) : ¬ IsBdrySide t s := by
  rintro ⟨i, rfl, rfl⟩; rcases fin3_cases c with rfl | rfl | rfl
  · exact hs rfl
  · exact hv i rfl
  · exact hv (spineNextFin i) rfl

private def interiorVertCornerStep {k : ℕ} (v : SpineFaceVert k)
    (hv : ∀ j : Fin k, v ≠ .bdry j) : Equiv.Perm (SpineFaceCornerAt v) where
  toFun x :=
    have hnb := not_isBdrySide_of_verts_ne_bdry (x.2.symm ▸ hv) _
      (spineNextFin_ne_self (by decide) x.1.2)
    ⟨cornerStepNext x.1.1 x.1.2 hnb, (cornerStepNext_verts x.1.1 x.1.2 hnb).trans x.2⟩
  invFun x :=
    have hnb := not_isBdrySide_of_verts_ne_bdry (x.2.symm ▸ hv) _
      (spinePrevFin_ne_self (by decide) x.1.2)
    ⟨cornerStepPrev x.1.1 x.1.2 hnb, (cornerStepPrev_verts x.1.1 x.1.2 hnb).trans x.2⟩
  left_inv x := by ext1; simp [cornerStepNext, cornerStepPrev]
  right_inv x := by ext1; simp [cornerStepNext, cornerStepPrev]

private lemma spineNextFin_iterate_zero_eq {n : ℕ} [NeZero n] (r : Fin n) :
    (spineNextFin^[r.1]) ⟨0, NeZero.pos n⟩ = r := by
  suffices ∀ m : ℕ, (spineNextFin^[m]) ⟨0, NeZero.pos n⟩ = ⟨m % n, Nat.mod_lt m (NeZero.pos n)⟩ by
    rw [this]; ext; exact Nat.mod_eq_of_lt r.2
  intro m; induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', ih]; ext; simp [val_spineNextFin, Nat.add_mod]

private lemma card_and_exists_iterate_of_fin_cycle {α : Type*} [Fintype α] {n : ℕ} [NeZero n]
    (step : Equiv.Perm α) (f : Fin n → α) (hbij : Function.Bijective f)
    (hstep : ∀ r : Fin n, step (f r) = f (spineNextFin r)) :
    Fintype.card α = n ∧ ∃ c₀ : α, ∀ x : α, ∃ r < Fintype.card α, (step^[r]) c₀ = x := by
  have hcard : Fintype.card α = n := by
    rw [← Fintype.card_congr (Equiv.ofBijective f hbij), Fintype.card_fin]
  have hiter : ∀ (m : ℕ) (r : Fin n), (step^[m]) (f r) = f ((spineNextFin^[m]) r) := by
    intro m r; induction m generalizing r with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply, hstep, ih, ← Function.iterate_succ_apply]
  refine ⟨hcard, f ⟨0, NeZero.pos n⟩, fun x ↦ ?_⟩
  rcases hbij.2 x with ⟨r, rfl⟩
  exact ⟨r.1, hcard ▸ r.2, by rw [hiter, spineNextFin_iterate_zero_eq]⟩

/-- Cyclic corner-step permutation on the corners incident to `.center`. -/
def centerCornerStep {k : ℕ} : Equiv.Perm (SpineFaceCornerAt (k := k) .center) :=
  interiorVertCornerStep .center (fun _ h ↦ by cases h)

theorem centerCornerStep_val {k : ℕ} (x : SpineFaceCornerAt (k := k) .center)
    (h : ¬ IsBdrySide x.1.1 (spineNextFin x.1.2)) :
    (centerCornerStep x).1 = cornerStepNext x.1.1 x.1.2 h := by rfl

private def centerCornerMap {k : ℕ}
    (r : Fin (if k ≤ 9 then k else spineRingCount k)) : SpineFaceCornerAt (k := k) .center :=
  if hk : k ≤ 9 then ⟨(.bdryTri ⟨r.1, by simpa [hk] using r.2⟩, 0), by simp [hk]⟩
  else ⟨(.wheelTri ⟨r.1, by simpa [hk] using r.2⟩, 0), by simp⟩

private lemma centerCorner_cycle {k : ℕ} [NeZero k] :
    Fintype.card (SpineFaceCornerAt (k := k) .center) =
        (if k ≤ 9 then k else spineRingCount k) ∧
      ∃ c₀ : SpineFaceCornerAt (k := k) .center, ∀ x : SpineFaceCornerAt (k := k) .center,
        ∃ r < Fintype.card (SpineFaceCornerAt (k := k) .center),
          (centerCornerStep^[r]) c₀ = x := by
  have : NeZero (if k ≤ 9 then k else spineRingCount k) := ⟨by
    split_ifs with hk
    · exact NeZero.ne k
    · have := four_le_spineRingCount (Nat.lt_of_not_ge hk); omega⟩
  refine card_and_exists_iterate_of_fin_cycle centerCornerStep centerCornerMap
    ⟨fun r₁ r₂ h ↦ ?_, fun ⟨⟨t, c⟩, hv⟩ ↦ ?_⟩ (fun r ↦ ?_)
  · dsimp only [centerCornerMap] at h; by_cases hk : k ≤ 9
    · simp only [hk, ↓reduceDIte, Subtype.mk.injEq, Prod.mk.injEq, SpineFaceTri.bdryTri.injEq,
        Fin.mk.injEq, and_true] at h; exact Fin.ext h
    · simp only [hk, ↓reduceDIte, Subtype.mk.injEq, Prod.mk.injEq, SpineFaceTri.wheelTri.injEq,
        Fin.mk.injEq, and_true] at h; exact Fin.ext h
  · rcases fin3_cases c with rfl | rfl | rfl
    · cases t with
      | bdryTri i =>
        by_cases hk : k ≤ 9
        · exact ⟨⟨i.1, by simp [hk]⟩, by ext1; simp [centerCornerMap, hk]⟩
        · rw [SpineFaceTri.verts_bdryTri_zero_of_gt_nine (Nat.lt_of_not_ge hk)] at hv; cases hv
      | transTri _ => simp at hv
      | wheelTri l =>
        by_cases hk : k ≤ 9
        · exact absurd (nine_lt_of_spineRingCount_pos l.pos) (by omega)
        · exact ⟨⟨l.1, by simp [hk]⟩, by ext1; simp [centerCornerMap, hk]⟩
    · cases t <;> simp at hv
    · cases t <;> simp at hv
  · ext1; by_cases hk : k ≤ 9
    · have hr : centerCornerMap r =
          ⟨(.bdryTri ⟨r.1, by simpa [hk] using r.2⟩, 0), by simp [hk]⟩ := by
        simp [centerCornerMap, hk]
      have hr' : (centerCornerMap (spineNextFin r)).1 =
          (.bdryTri ⟨(spineNextFin r).1, by simpa [hk] using (spineNextFin r).2⟩, 0) := by
        simp [centerCornerMap, hk]
      rw [hr, hr', centerCornerStep_val ⟨_, _⟩ (by simp)]
      simp only [cornerStepNext_def, spineNextFin_fin3_zero,
        interiorSidePartner_val_bdryTri_one_of_le_nine hk, spineNextFin_fin3_two]
      exact Prod.ext (congrArg SpineFaceTri.bdryTri (by ext; simp [val_spineNextFin, hk])) rfl
    · have hr : centerCornerMap r =
          ⟨(.wheelTri ⟨r.1, by simpa [hk] using r.2⟩, 0), by simp⟩ := by
        simp [centerCornerMap, hk]
      have hr' : (centerCornerMap (spineNextFin r)).1 =
          (.wheelTri ⟨(spineNextFin r).1, by simpa [hk] using (spineNextFin r).2⟩, 0) := by
        simp [centerCornerMap, hk]
      rw [hr, hr', centerCornerStep_val ⟨_, _⟩ (by simp)]
      simp only [cornerStepNext_def, spineNextFin_fin3_zero,
        interiorSidePartner_val_wheelTri_one, spineNextFin_fin3_two]
      exact Prod.ext (congrArg SpineFaceTri.wheelTri (by ext; simp [val_spineNextFin, hk])) rfl

/-- Number of triangle corners at `.center` is $k$ for $k \le 9$ and $m_F$ for $k > 9$. -/
theorem card_spineFaceCornerAt_center {k : ℕ} [NeZero k] :
    Fintype.card (SpineFaceCornerAt (k := k) .center) =
      if k ≤ 9 then k else spineRingCount k := centerCorner_cycle.1

/-- All corners at `.center` form a single cyclic orbit under `centerCornerStep`. -/
theorem exists_iterate_centerCornerStep {k : ℕ} [NeZero k] :
    ∃ c₀ : SpineFaceCornerAt (k := k) .center, ∀ x : SpineFaceCornerAt (k := k) .center,
      ∃ r < Fintype.card (SpineFaceCornerAt (k := k) .center),
        (centerCornerStep^[r]) c₀ = x := centerCorner_cycle.2

/-- Number of boundary edges in sector $\ell$ of a $k$-gon spine $2$-face ($k > 9$). -/
def spineSectorLen {k : ℕ} (_hk : 9 < k) (l : Fin (spineRingCount k)) : ℕ :=
  min ((l.1 + 1) * Nat.sqrt k) k - l.1 * Nat.sqrt k
theorem spineSectorLen_def {k : ℕ} (hk : 9 < k) (l : Fin (spineRingCount k)) :
    spineSectorLen hk l = min ((l.1 + 1) * Nat.sqrt k) k - l.1 * Nat.sqrt k := by rfl

lemma spineSectorLen_pos_and_le {k : ℕ} (hk : 9 < k) (l : Fin (spineRingCount k)) :
    1 ≤ spineSectorLen hk l ∧ spineSectorLen hk l ≤ Nat.sqrt k := by
  have hs : 3 ≤ Nat.sqrt k := three_le_sqrt_of_gt_nine hk
  have hb := (annulus_bounds_of_gt_nine hk).1
  rw [show spineDegreeParam k - 1 = Nat.sqrt k by rw [spineDegreeParam_def]; omega] at hb
  have hl_mul : l.1 * Nat.sqrt k ≤ (spineRingCount k - 1) * Nat.sqrt k :=
    Nat.mul_le_mul_right _ (by omega)
  rw [spineSectorLen_def, add_one_mul]; omega

lemma add_lt_of_lt_spineSectorLen {k : ℕ} (hk : 9 < k) (l : Fin (spineRingCount k)) {q : ℕ}
    (hq : q < spineSectorLen hk l) : l.1 * Nat.sqrt k + q < k := by
  rw [spineSectorLen_def] at hq; omega

lemma spineSectorOf_eq_iff {k : ℕ} (hk : 9 < k) (i : Fin k) (l : Fin (spineRingCount k)) :
    spineSectorOf hk i = l ↔
      l.1 * Nat.sqrt k ≤ i.1 ∧ i.1 < l.1 * Nat.sqrt k + spineSectorLen hk l := by
  have hs : 0 < Nat.sqrt k := by linarith [three_le_sqrt_of_gt_nine hk]
  have hb := (annulus_bounds_of_gt_nine hk).1
  rw [show spineDegreeParam k - 1 = Nat.sqrt k by rw [spineDegreeParam_def]; omega] at hb
  have hl_lt : l.1 * Nat.sqrt k < k := lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hb
  rw [Fin.ext_iff, val_spineSectorOf, div_eq_iff_bounds hs, spineSectorLen_def, add_one_mul]
  have := i.2; omega

/-- Cyclic corner-step permutation on the corners incident to `.ring l`. -/
def ringCornerStep {k : ℕ} (l : Fin (spineRingCount k)) :
    Equiv.Perm (SpineFaceCornerAt (.ring l)) :=
  interiorVertCornerStep (.ring l) (fun _ h ↦ by cases h)

theorem ringCornerStep_val {k : ℕ} (l : Fin (spineRingCount k))
    (x : SpineFaceCornerAt (.ring l)) (h : ¬ IsBdrySide x.1.1 (spineNextFin x.1.2)) :
    (ringCornerStep l x).1 = cornerStepNext x.1.1 x.1.2 h := by rfl

lemma val_spineTransBdryIdx_prev {k : ℕ} (hk : 9 < k) (l : Fin (spineRingCount k)) :
    (spineTransBdryIdx hk (spinePrevFin l)).1 = l.1 * Nat.sqrt k := by
  by_cases hl0 : l.1 = 0
  · have hm : 4 ≤ spineRingCount k := four_le_spineRingCount hk
    rw [val_spineTransBdryIdx_of_not_lt hk (by rw [val_spinePrevFin_of_zero hl0]; omega),
      hl0, zero_mul]
  · have hl_pos : 0 < l.1 := Nat.pos_of_ne_zero hl0
    have hp_val := val_spinePrevFin_of_pos hl_pos
    rw [val_spineTransBdryIdx_of_lt hk (by omega), hp_val, Nat.sub_add_cancel hl_pos]

lemma spineNextFin_sector_last {k : ℕ} (hk : 9 < k) (l : Fin (spineRingCount k)) {q : ℕ}
    (hlast : q + 1 = spineSectorLen hk l) :
    spineNextFin ⟨l.1 * Nat.sqrt k + q, add_lt_of_lt_spineSectorLen hk l (by omega)⟩ =
      spineTransBdryIdx hk l := by
  have hd : spineDegreeParam k - 1 = Nat.sqrt k := by rw [spineDegreeParam_def]; omega
  have hadd := add_one_mul l.1 (Nat.sqrt k)
  by_cases hl : l.1 + 1 < spineRingCount k
  · have hb := (annulus_bounds_of_gt_nine hk).1; rw [hd] at hb
    have hmul_lt : (l.1 + 1) * Nat.sqrt k < k :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hb
    have hlen : spineSectorLen hk l = Nat.sqrt k := by
      rw [spineSectorLen_def, min_eq_left hmul_lt.le, hadd]; omega
    ext; rw [val_spineNextFin_of_lt (by dsimp only; omega), val_spineTransBdryIdx_of_lt hk hl]
    dsimp only; omega
  · have hm_eq : l.1 + 1 = spineRingCount k := by omega
    have hb := (annulus_bounds_of_gt_nine hk).2; rw [hd, ← hm_eq] at hb
    have hb1 := (annulus_bounds_of_gt_nine hk).1; rw [hd] at hb1
    have hl_lt : l.1 * Nat.sqrt k < k := lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hb1
    have hlen : l.1 * Nat.sqrt k + spineSectorLen hk l = k := by
      rw [spineSectorLen_def, min_eq_right hb]; omega
    ext; rw [val_spineNextFin_of_eq (by dsimp only; omega), val_spineTransBdryIdx_of_not_lt hk hl]

lemma spineNextFin_sector_of_lt {k : ℕ} (hk : 9 < k) (l : Fin (spineRingCount k)) {q : ℕ}
    (hq : q + 1 < spineSectorLen hk l) :
    spineNextFin ⟨l.1 * Nat.sqrt k + q, add_lt_of_lt_spineSectorLen hk l (by omega)⟩ =
        ⟨l.1 * Nat.sqrt k + (q + 1), add_lt_of_lt_spineSectorLen hk l hq⟩ ∧
      spineNextFin ⟨l.1 * Nat.sqrt k + q, add_lt_of_lt_spineSectorLen hk l (by omega)⟩ ≠
        spineTransBdryIdx hk l := by
  have hidx_lt : (l.1 * Nat.sqrt k + q) + 1 < k := by
    have := add_lt_of_lt_spineSectorLen hk l hq; omega
  refine ⟨by ext; exact val_spineNextFin_of_lt (by dsimp only; exact hidx_lt), fun heq ↦ ?_⟩
  have hv := congrArg Fin.val heq
  rw [val_spineNextFin_of_lt (by dsimp only; exact hidx_lt)] at hv; dsimp only at hv
  by_cases hl : l.1 + 1 < spineRingCount k
  · rw [val_spineTransBdryIdx_of_lt hk hl, add_one_mul] at hv
    have := (spineSectorLen_pos_and_le hk l).2; omega
  · rw [val_spineTransBdryIdx_of_not_lt hk hl] at hv; omega

private def ringCornerMap {k : ℕ} (hk : 9 < k) (l : Fin (spineRingCount k))
    (r : Fin (spineSectorLen hk l + 4)) : SpineFaceCornerAt (.ring l) :=
  if h0 : r.1 = 0 then ⟨(.wheelTri l, 1), by simp⟩
  else if h1 : r.1 = 1 then ⟨(.wheelTri (spinePrevFin l), 2), by simp⟩
  else if h2 : r.1 = 2 then ⟨(.transTri (spinePrevFin l), 2), by simp⟩
  else if hr3 : r.1 < spineSectorLen hk l + 3 then
    let i : Fin k := ⟨l.1 * Nat.sqrt k + (r.1 - 3), add_lt_of_lt_spineSectorLen hk l (by omega)⟩
    ⟨(.bdryTri i, 0), by
      rw [SpineFaceTri.verts_bdryTri_zero_of_gt_nine hk,
        (spineSectorOf_eq_iff hk i l).mpr ⟨Nat.le_add_right _ _,
          Nat.add_lt_add_left (by omega) _⟩]⟩
  else ⟨(.transTri l, 0), by simp⟩

private lemma ringCorner_cycle {k : ℕ} (hk : 9 < k) (l : Fin (spineRingCount k)) :
    Fintype.card (SpineFaceCornerAt (.ring l)) = spineSectorLen hk l + 4 ∧
      ∃ c₀ : SpineFaceCornerAt (.ring l), ∀ x : SpineFaceCornerAt (.ring l),
        ∃ r < Fintype.card (SpineFaceCornerAt (.ring l)),
          ((ringCornerStep l)^[r]) c₀ = x := by
  have : NeZero (spineSectorLen hk l + 4) := ⟨by omega⟩
  have hlen_pos := (spineSectorLen_pos_and_le hk l).1
  let f := ringCornerMap hk l
  refine card_and_exists_iterate_of_fin_cycle (ringCornerStep l) f
    ⟨fun r₁ r₂ h ↦ ?_, fun ⟨⟨t, c⟩, hv⟩ ↦ ?_⟩ (fun r ↦ ?_)
  · have hv := congrArg Subtype.val h; dsimp only [f, ringCornerMap] at hv
    ext; split_ifs at hv <;> simp at hv <;> omega
  · have hval : ∀ r, (f r).1 = (t, c) → f r = ⟨(t, c), hv⟩ := fun _ h ↦ Subtype.ext h
    rcases fin3_cases c with rfl | rfl | rfl
    · cases t with
      | bdryTri i =>
        have hb := (spineSectorOf_eq_iff hk i l).mp
          (by simpa [SpineFaceTri.verts_bdryTri_zero_of_gt_nine hk] using hv)
        refine ⟨⟨i.1 - l.1 * Nat.sqrt k + 3, by omega⟩, hval _ ?_⟩
        dsimp [f, ringCornerMap]; split_ifs <;> try omega
        exact Prod.ext (congrArg SpineFaceTri.bdryTri (by ext; dsimp only; omega)) rfl
      | transTri l' =>
        cases (by simpa using hv : l' = l)
        refine ⟨⟨spineSectorLen hk l + 3, by omega⟩, hval _ ?_⟩
        dsimp [f, ringCornerMap]; split_ifs <;> first | rfl | omega
      | wheelTri _ => simp at hv
    · cases t with
      | wheelTri l' => cases (by simpa using hv : l' = l); exact ⟨⟨0, by omega⟩, hval _ rfl⟩
      | _ => simp at hv
    · cases t with
      | transTri l' =>
        cases (by rw [← spineNextFin_eq_iff]; simpa using hv : l' = spinePrevFin l)
        exact ⟨⟨2, by omega⟩, hval _ (by dsimp [f, ringCornerMap])⟩
      | wheelTri l' =>
        cases (by rw [← spineNextFin_eq_iff]; simpa using hv : l' = spinePrevFin l)
        exact ⟨⟨1, by omega⟩, hval _ (by dsimp [f, ringCornerMap])⟩
      | bdryTri _ => simp at hv
  · have he_val : ∀ s : Fin (spineSectorLen hk l + 4),
        (s.1 = 0 → (f s).1 = (.wheelTri l, 1)) ∧
        (s.1 = 1 → (f s).1 = (.wheelTri (spinePrevFin l), 2)) ∧
        (s.1 = 2 → (f s).1 = (.transTri (spinePrevFin l), 2)) ∧
        (∀ (_ : 3 ≤ s.1) (hlt : s.1 < spineSectorLen hk l + 3),
          (f s).1 = (.bdryTri ⟨l.1 * Nat.sqrt k + (s.1 - 3),
            add_lt_of_lt_spineSectorLen hk l (by omega)⟩, 0)) ∧
        (s.1 = spineSectorLen hk l + 3 → (f s).1 = (.transTri l, 0)) := fun s ↦ by
      refine ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ _ ↦ ?_, fun _ ↦ ?_⟩ <;>
        (dsimp only [f, ringCornerMap]; split_ifs <;> first | rfl | omega)
    have hcs : ∀ {p : SpineFaceTri k × Fin 3} (hp : (f r).1 = p)
        (hp_nb : ¬ IsBdrySide p.1 (spineNextFin p.2)),
        (ringCornerStep l (f r)).1 = cornerStepNext p.1 p.2 hp_nb := fun hp hp_nb ↦ by
      have hnb : ¬ IsBdrySide (f r).1.1 (spineNextFin (f r).1.2) := by
        rw [congrArg Prod.fst hp, congrArg Prod.snd hp]; exact hp_nb
      exact (ringCornerStep_val l (f r) hnb).trans (cornerStepNext_congr hp hnb hp_nb)
    ext1; by_cases h0 : r.1 = 0
    · rw [hcs ((he_val r).1 h0) (by simp),
        (he_val (spineNextFin r)).2.1 (by rw [val_spineNextFin_of_lt (by omega), h0])]
      simp [cornerStepNext_def]
    · by_cases h1 : r.1 = 1
      · rw [hcs ((he_val r).2.1 h1) (by simp),
          (he_val (spineNextFin r)).2.2.1 (by rw [val_spineNextFin_of_lt (by omega), h1])]
        simp [cornerStepNext_def]
      · by_cases h2 : r.1 = 2
        · have hr3 : (spineNextFin r).1 = 3 := by rw [val_spineNextFin_of_lt (by omega), h2]
          rw [hcs ((he_val r).2.2.1 h2) (by simp),
            (he_val (spineNextFin r)).2.2.2.1 (by omega) (by omega)]
          simp only [cornerStepNext_def, spineNextFin_fin3_two,
            interiorSidePartner_val_transTri_zero]
          exact Prod.ext (congrArg SpineFaceTri.bdryTri (by
            ext; dsimp only; have := val_spineTransBdryIdx_prev hk l; omega)) rfl
        · by_cases h3 : r.1 < spineSectorLen hk l + 3
          · let q := r.1 - 3; have hq : q < spineSectorLen hk l := by omega
            let idx : Fin k := ⟨l.1 * Nat.sqrt k + q, add_lt_of_lt_spineSectorLen hk l hq⟩
            have hsec_idx : spineSectorOf hk idx = l :=
              (spineSectorOf_eq_iff hk idx l).mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hq _⟩
            rw [hcs ((he_val r).2.2.2.1 (by omega) h3) (by simp)]
            change cornerStepNext (.bdryTri idx) 0 _ = _; rw [cornerStepNext_def]
            simp only [spineNextFin_fin3_zero, interiorSidePartner_val_bdryTri_one_of_gt_nine hk,
              hsec_idx]
            by_cases hlast : q + 1 = spineSectorLen hk l
            · have hlast_eq : spineNextFin idx = spineTransBdryIdx hk l :=
                spineNextFin_sector_last hk l hlast
              have hr_next : (spineNextFin r).1 = spineSectorLen hk l + 3 := by
                rw [val_spineNextFin_of_lt (by omega)]; omega
              rw [(he_val (spineNextFin r)).2.2.2.2 hr_next]; simp [hlast_eq]
            · have hq1 : q + 1 < spineSectorLen hk l := by omega
              rcases spineNextFin_sector_of_lt hk l hq1 with ⟨hnext_eq, hnext_ne⟩
              have hr_next : (spineNextFin r).1 = q + 4 := by
                rw [val_spineNextFin_of_lt (by omega)]; omega
              have hnext_eq' : spineNextFin idx =
                ⟨l.1 * Nat.sqrt k + (q + 1), add_lt_of_lt_spineSectorLen hk l hq1⟩ := hnext_eq
              have hnext_ne' : spineNextFin idx ≠ spineTransBdryIdx hk l := hnext_ne
              rw [(he_val (spineNextFin r)).2.2.2.1 (by omega) (by omega)]
              simp only [hnext_ne', ↓reduceIte, spineNextFin_fin3_two]; rw [hnext_eq']
              exact Prod.ext (congrArg SpineFaceTri.bdryTri (by ext; dsimp only; omega)) rfl
          · rw [hcs ((he_val r).2.2.2.2 (by omega)) (by simp),
              (he_val (spineNextFin r)).1 (val_spineNextFin_of_eq (by omega))]
            simp [cornerStepNext_def]

/-- Exact corner count `spineSectorLen hk l + 4` around `.ring l` for $k > 9$. -/
theorem card_spineFaceCornerAt_ring {k : ℕ} (hk : 9 < k) (l : Fin (spineRingCount k)) :
    Fintype.card (SpineFaceCornerAt (.ring l)) = spineSectorLen hk l + 4 :=
  (ringCorner_cycle hk l).1

/-- Number of corners around `.ring l` is at most $d_F + 3$. -/
theorem card_spineFaceCornerAt_ring_le {k : ℕ} (hk : 9 < k) (l : Fin (spineRingCount k)) :
    Fintype.card (SpineFaceCornerAt (.ring l)) ≤ spineDegreeParam k + 3 := by
  rw [card_spineFaceCornerAt_ring hk l, spineDegreeParam_def]
  have := (spineSectorLen_pos_and_le hk l).2; omega

/-- All corners at `.ring l` ($k > 9$) form a single cyclic orbit under `ringCornerStep l`. -/
theorem exists_iterate_ringCornerStep {k : ℕ} (hk : 9 < k) (l : Fin (spineRingCount k)) :
    ∃ c₀ : SpineFaceCornerAt (.ring l), ∀ x : SpineFaceCornerAt (.ring l),
      ∃ r < Fintype.card (SpineFaceCornerAt (.ring l)), ((ringCornerStep l)^[r]) c₀ = x :=
  (ringCorner_cycle hk l).2

/-- **Boundary vertex corner-chain theorem**:
for every $k$ and $i \in \mathrm{Fin}\,k$, the corners `(t, c)` with `t.verts c = .bdry i` form a
single open chain under `cornerStepNext` from `(.bdryTri i, 1)` to `(.bdryTri (spinePrevFin i), 2)`
of length $3$ at sector boundaries ($k > 9$) and length $2$ otherwise. -/
theorem bdryCorner_chain {k : ℕ} (i : Fin k) :
    (∀ x : SpineFaceCornerAt (.bdry i),
      x.1 = (.bdryTri i, 1) ∨ x.1 = (.bdryTri (spinePrevFin i), 2) ∨
        ∃ hk : 9 < k,
          i = spineTransBdryIdx hk (spineSectorOf hk (spinePrevFin i)) ∧
          x.1 = (.transTri (spineSectorOf hk (spinePrevFin i)), 1)) ∧
    (if hk : 9 < k then
      if i = spineTransBdryIdx hk (spineSectorOf hk (spinePrevFin i)) then
        cornerStepNext (.bdryTri i) 1 (by simp) =
            (.transTri (spineSectorOf hk (spinePrevFin i)), 1) ∧
          cornerStepNext (.transTri (spineSectorOf hk (spinePrevFin i))) 1 (by simp) =
            (.bdryTri (spinePrevFin i), 2)
      else cornerStepNext (.bdryTri i) 1 (by simp) = (.bdryTri (spinePrevFin i), 2)
    else cornerStepNext (.bdryTri i) 1 (by simp) = (.bdryTri (spinePrevFin i), 2)) := by
  refine ⟨fun ⟨⟨t, c⟩, hv⟩ ↦ ?_, ?_⟩
  · rcases fin3_cases c with rfl | rfl | rfl
    · cases t with | bdryTri _ => (simp at hv; split_ifs at hv) | _ => simp at hv
    · cases t with
      | bdryTri j =>
        simp only [SpineFaceTri.verts_bdryTri_one, SpineFaceVert.bdry.injEq] at hv
        subst hv; exact Or.inl rfl
      | transTri l =>
        have hk : 9 < k := nine_lt_of_spineRingCount_pos l.pos
        simp only [SpineFaceTri.verts_transTri_one, SpineFaceVert.bdry.injEq] at hv
        have hl : l = spineSectorOf hk (spinePrevFin i) := by
          rw [← hv, spineSectorOf_prev_spineTransBdryIdx]
        exact Or.inr (Or.inr ⟨hk, hv.symm.trans (congrArg (spineTransBdryIdx hk) hl), by simp [hl]⟩)
      | wheelTri _ => simp at hv
    · cases t with
      | bdryTri j =>
        simp only [SpineFaceTri.verts_bdryTri_two, SpineFaceVert.bdry.injEq,
          spineNextFin_eq_iff] at hv
        subst hv; exact Or.inr (Or.inl rfl)
      | _ => simp at hv
  · split_ifs with hk htr
    · refine ⟨?_, ?_⟩
      · simp only [cornerStepNext_def, spineNextFin_fin3_one,
          interiorSidePartner_val_bdryTri_two_of_gt_nine hk]; split_ifs; simp
      · simp only [cornerStepNext_def, spineNextFin_fin3_one, interiorSidePartner_val_transTri_two]
        exact Prod.ext (congrArg (SpineFaceTri.bdryTri ∘ spinePrevFin) htr.symm) rfl
    · simp only [cornerStepNext_def, spineNextFin_fin3_one,
        interiorSidePartner_val_bdryTri_two_of_gt_nine hk]; split_ifs; simp
    · have hk9 : k ≤ 9 := by omega
      simp [cornerStepNext_def, interiorSidePartner_val_bdryTri_two_of_le_nine hk9]

/-- Characterizes the unique entering boundary-side corner `(.bdryTri i, 1)` at `.bdry i`. -/
theorem isBdrySide_prev_iff_bdryCorner_start {k : ℕ} (i : Fin k) (x : SpineFaceCornerAt (.bdry i)) :
    IsBdrySide x.1.1 (spinePrevFin x.1.2) ↔ x.1 = (.bdryTri i, 1) := by
  refine ⟨fun ⟨j, ht, hs⟩ ↦ ?_, fun hx ↦ by rw [congrArg Prod.fst hx, congrArg Prod.snd hx]; simp⟩
  have hc : x.1.2 = 1 := by simpa using congrArg spineNextFin hs
  have hv := x.2; rw [ht, hc, SpineFaceTri.verts_bdryTri_one, SpineFaceVert.bdry.injEq] at hv
  exact Prod.ext (ht.trans (congrArg SpineFaceTri.bdryTri hv)) hc

/-- Characterizes the unique exiting boundary-side corner `(.bdryTri (spinePrevFin i), 2)` at
`.bdry i`. -/
theorem isBdrySide_next_iff_bdryCorner_end {k : ℕ} (i : Fin k) (x : SpineFaceCornerAt (.bdry i)) :
    IsBdrySide x.1.1 (spineNextFin x.1.2) ↔ x.1 = (.bdryTri (spinePrevFin i), 2) := by
  refine ⟨fun ⟨j, ht, hs⟩ ↦ ?_, fun hx ↦ by rw [congrArg Prod.fst hx, congrArg Prod.snd hx]; simp⟩
  have hc : x.1.2 = 2 := by simpa using congrArg spinePrevFin hs
  have hv := x.2
  rw [ht, hc, SpineFaceTri.verts_bdryTri_two, SpineFaceVert.bdry.injEq, spineNextFin_eq_iff] at hv
  exact Prod.ext (ht.trans (congrArg SpineFaceTri.bdryTri hv)) hc

/-- Exact number of triangle corners meeting at `.bdry i`: $3$ at sector transition boundary
vertices for $k > 9$, and $2$ otherwise. -/
theorem card_spineFaceCornerAt_bdry {k : ℕ} (i : Fin k) :
    Fintype.card (SpineFaceCornerAt (.bdry i)) =
      if hk : 9 < k then
        if i = spineTransBdryIdx hk (spineSectorOf hk (spinePrevFin i)) then 3 else 2
      else 2 := by
  classical
  have hcard : ∀ (s : Finset (SpineFaceTri k × Fin 3)),
      (∀ p, (∃ x : SpineFaceCornerAt (.bdry i), x.1 = p) ↔ p ∈ s) →
      Fintype.card (SpineFaceCornerAt (.bdry i)) = s.card := fun s hs ↦ by
    rw [← Finset.card_univ, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
    congr 1; ext p; simp [hs]
  have htwo : ¬ (∃ hk : 9 < k, i = spineTransBdryIdx hk (spineSectorOf hk (spinePrevFin i))) →
      Fintype.card (SpineFaceCornerAt (.bdry i)) = 2 := fun hno ↦ by
    rw [hcard {(.bdryTri i, 1), (.bdryTri (spinePrevFin i), 2)}]
    · simp
    · intro p; refine ⟨fun ⟨x, hx⟩ ↦ ?_, ?_⟩
      · subst hx; rcases (bdryCorner_chain i).1 x with h | h | ⟨hk, htr, _⟩
        · simp [h]
        · simp [h]
        · exact absurd ⟨hk, htr⟩ hno
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (rfl | rfl) <;> exact ⟨⟨_, by simp⟩, rfl⟩
  split_ifs with hk htr
  · rw [hcard {(.bdryTri i, 1), (.bdryTri (spinePrevFin i), 2),
      (.transTri (spineSectorOf hk (spinePrevFin i)), 1)}]
    · simp
    · intro p; refine ⟨fun ⟨x, hx⟩ ↦ ?_, ?_⟩
      · subst hx; rcases (bdryCorner_chain i).1 x with h | h | ⟨_, _, h⟩ <;> simp [h]
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (rfl | rfl | rfl)
        · exact ⟨⟨_, by simp⟩, rfl⟩
        · exact ⟨⟨_, by simp⟩, rfl⟩
        · exact ⟨⟨(.transTri (spineSectorOf hk (spinePrevFin i)), 1),
            congrArg SpineFaceVert.bdry htr.symm⟩, rfl⟩
  · exact htwo (fun ⟨_, h⟩ ↦ htr h)
  · exact htwo (fun ⟨h, _⟩ ↦ hk h)

@[simp] theorem card_spineFaceCornerAt_bdry_of_le_nine {k : ℕ} (hk : k ≤ 9) (i : Fin k) :
    Fintype.card (SpineFaceCornerAt (.bdry i)) = 2 := by
  simp [card_spineFaceCornerAt_bdry, show ¬ 9 < k by omega]

/-- At most $3$ triangle corners meet at each boundary vertex `.bdry i` (`retriangulate.tex`,
line 84). -/
theorem card_spineFaceCornerAt_bdry_le {k : ℕ} (i : Fin k) :
    Fintype.card (SpineFaceCornerAt (.bdry i)) ≤ 3 := by
  rw [card_spineFaceCornerAt_bdry]; split_ifs <;> omega

end Papers.arxiv_2512_05779
