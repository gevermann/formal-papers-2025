module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juvenal Murwanashyaka, "A non-sequential
   arithmetical theory with pairing", arXiv:2509.15191 (v1), https://arxiv.org/abs/2509.15191v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_15191.AmbientTree

/-!
# The Non-Standard Tree Set $\mathbb{T}$, Rank, Successor, and $\chi$

This module constructs the inductively generated non-standard tree subset $\mathbb{T} \subseteq
\mathbb{B}$, its stage rank $\mathsf{rk}$, the successor and predecessor bijections
$\mathrm{S}^{\mathcal{M}}$, $\mathrm{P}^{\mathcal{M}}$ (together with integer iterates
$(\mathrm{S}^{\mathcal{M}})^r$), and the right-leaf label $\chi : \mathbb{T} \to \mathbb{Z}$
(`cantor_robinson.tex`, lines 1292–1427 and 1536–1550) for Juvenal Murwanashyaka,
*"A non-sequential arithmetical theory with pairing"* (`arXiv:2509.15191v1`).

## Main declarations

* **Non-standard tree set $\mathbb{T}$**: `TStage`, `TSet`, `dConst_mem_TSet`, `bPair_mem_TSet`,
  `rMap_mem_TSet`, `aMap_mem_TSet`, `bPair_mem_TSet_iff`, `rMap_mem_TSet_iff`,
  `aMap_mem_TSet_iff`, `tRank`, and `TSet_induction`.
* **Operations on $\mathbb{T}$**: `tSucc`, `tPred`, `tSuccZ`, `tChi`, cancellation/injectivity
  (`tSucc_tPred`, `tPred_tSucc`, `tSucc_iterate_ne_self`, `tSuccZ_ne_self`, `tSuccZ_add`), and
  right-leaf label lemmas (`tChi_tSucc`, `tChi_tPred`, `tChi_tSuccZ`).

All proofs in this module rely only on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2509_15191

/-! ### The non-standard tree set $\mathbb{T}$ and its rank -/

/-- Recursive stages $\mathbb{T}_n \subseteq \mathbb{B}$ generating the non-standard part
$\mathbb{T}$: $\mathbb{T}_0 = \{\mathsf{d}^m_n \mid (n, m) \in \mathbb{N} \times \mathbb{Z}\}$,
and $\mathbb{T}_{n+1}$ closes $\mathbb{T}_n$ under pairing
$\langle \cdot, \cdot \rangle^{\mathcal{B}}$ and all operators $\mathcal{R}_m$
($m \in \mathbb{Z}$). -/
def TStage : ℕ → Set BModel
  | 0 => {x : BModel | ∃ (n : ℕ) (m : ℤ), x = dConst n m}
  | k + 1 =>
    TStage k ∪
      {x : BModel | ∃ w ∈ TStage k, ∃ v ∈ TStage k, x = bPair w v} ∪
      {x : BModel | ∃ m : ℤ, ∃ w ∈ TStage k, x = rMap m w}

@[simp]
theorem mem_TStage_zero {x : BModel} :
    x ∈ TStage 0 ↔ ∃ (n : ℕ) (m : ℤ), x = dConst n m := by rfl

theorem mem_TStage_succ {k : ℕ} {x : BModel} :
    x ∈ TStage (k + 1) ↔
      x ∈ TStage k ∨
      (∃ w ∈ TStage k, ∃ v ∈ TStage k, x = bPair w v) ∨
      (∃ m : ℤ, ∃ w ∈ TStage k, x = rMap m w) := by
  simp only [TStage, Set.mem_union, Set.mem_ofPred_eq, or_assoc]

theorem TStage_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : TStage k₁ ⊆ TStage k₂ := by
  induction h with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans (fun x hx ↦ mem_TStage_succ.mpr (Or.inl hx))

/-- The non-standard part $\mathbb{T} = \bigcup_{n \in \mathbb{N}} \mathbb{T}_n \subseteq
\mathbb{B}$. -/
def TSet : Set BModel := ⋃ k : ℕ, TStage k

theorem TSet_def : TSet = ⋃ k : ℕ, TStage k := by rfl

theorem mem_TSet_iff {x : BModel} : x ∈ TSet ↔ ∃ k : ℕ, x ∈ TStage k := by
  simp [TSet]

theorem TStage_subset_TSet (k : ℕ) : TStage k ⊆ TSet :=
  Set.subset_iUnion TStage k

/-- Every constant $\mathsf{d}^m_n$ belongs to `TSet`. -/
theorem dConst_mem_TSet (n : ℕ) (m : ℤ) : dConst n m ∈ TSet :=
  mem_TSet_iff.mpr ⟨0, mem_TStage_zero.mpr ⟨n, m, rfl⟩⟩

/-- `TSet` is closed under pairing `bPair`. -/
theorem bPair_mem_TSet {w v : BModel} (hw : w ∈ TSet) (hv : v ∈ TSet) :
    bPair w v ∈ TSet := by
  rcases mem_TSet_iff.mp hw with ⟨k₁, hk₁⟩
  rcases mem_TSet_iff.mp hv with ⟨k₂, hk₂⟩
  refine mem_TSet_iff.mpr ⟨max k₁ k₂ + 1, mem_TStage_succ.mpr (Or.inr (Or.inl ?_))⟩
  exact ⟨w, TStage_mono (le_max_left k₁ k₂) hk₁, v, TStage_mono (le_max_right k₁ k₂) hk₂, rfl⟩

/-- `TSet` is closed under `rMap m` for every `m : ℤ`. -/
theorem rMap_mem_TSet (m : ℤ) {w : BModel} (hw : w ∈ TSet) : rMap m w ∈ TSet := by
  rcases mem_TSet_iff.mp hw with ⟨k, hk⟩
  exact mem_TSet_iff.mpr ⟨k + 1, mem_TStage_succ.mpr (Or.inr (Or.inr ⟨m, w, hk, rfl⟩))⟩

/-- `TSet` is closed under `aMap n` for every `n : ℕ`. -/
theorem aMap_mem_TSet (n : ℕ) {w : BModel} (hw : w ∈ TSet) : aMap n w ∈ TSet := by
  induction n with
  | zero => simpa using hw
  | succ n ih =>
    cases n with
    | zero => simpa using hw
    | succ k => rw [aMap_add_two]; exact bPair_mem_TSet ih hw

/-- Decomposing a pair `bPair g₀ g₁ ∈ TStage k` shows `1 ≤ k`, `g₀ ∈ TStage k`, and
`g₁ ∈ TStage (k - 1)`. -/
theorem bPair_mem_TStage_elim :
    ∀ {k : ℕ} {g₀ g₁ : BModel}, bPair g₀ g₁ ∈ TStage k →
      1 ≤ k ∧ g₀ ∈ TStage k ∧ g₁ ∈ TStage (k - 1)
  | 0, g₀, g₁, h => by
    rcases mem_TStage_zero.mp h with ⟨n, m, heq⟩
    exact absurd heq (bPair_ne_dConst g₀ g₁ n m)
  | k + 1, g₀, g₁, h => by
    rcases mem_TStage_succ.mp h with hk | ⟨w, hw, v, hv, heq⟩ | ⟨m, w, hw, heq⟩
    · rcases bPair_mem_TStage_elim hk with ⟨_, hg₀, hg₁⟩
      exact ⟨Nat.succ_pos _, TStage_mono (Nat.le_succ k) hg₀,
        TStage_mono (Nat.sub_le k 1) hg₁⟩
    · rw [bPair_inj] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact ⟨Nat.succ_pos _, TStage_mono (Nat.le_succ k) hw, hv⟩
    · rw [rMap_eq_bPair, bPair_inj] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact ⟨Nat.succ_pos _, mem_TStage_succ.mpr (Or.inr (Or.inr ⟨m - 1, g₁, hw, rfl⟩)), hw⟩

/-- If `bPair g₀ g₁ ∈ TSet`, then both `g₀ ∈ TSet` and `g₁ ∈ TSet`. -/
theorem mem_TSet_of_bPair_mem_TSet {g₀ g₁ : BModel} (h : bPair g₀ g₁ ∈ TSet) :
    g₀ ∈ TSet ∧ g₁ ∈ TSet := by
  rcases mem_TSet_iff.mp h with ⟨k, hk⟩
  rcases bPair_mem_TStage_elim hk with ⟨_, hg₀, hg₁⟩
  exact ⟨TStage_subset_TSet k hg₀, TStage_subset_TSet (k - 1) hg₁⟩

/-- Membership characterization for `bPair g₀ g₁ ∈ TSet`. -/
@[simp]
theorem bPair_mem_TSet_iff {g₀ g₁ : BModel} :
    bPair g₀ g₁ ∈ TSet ↔ g₀ ∈ TSet ∧ g₁ ∈ TSet :=
  ⟨mem_TSet_of_bPair_mem_TSet, fun ⟨h₀, h₁⟩ ↦ bPair_mem_TSet h₀ h₁⟩

/-- Membership characterization for `rMap m w ∈ TSet`. -/
@[simp]
theorem rMap_mem_TSet_iff {m : ℤ} {w : BModel} : rMap m w ∈ TSet ↔ w ∈ TSet :=
  ⟨fun h ↦ by rw [rMap_eq_bPair] at h; exact (mem_TSet_of_bPair_mem_TSet h).2, rMap_mem_TSet m⟩

/-- Membership characterization for `aMap n w ∈ TSet` when `1 ≤ n`. -/
theorem aMap_mem_TSet_iff {n : ℕ} (hn : 1 ≤ n) {w : BModel} :
    aMap n w ∈ TSet ↔ w ∈ TSet := by
  refine ⟨fun h ↦ ?_, aMap_mem_TSet n⟩
  obtain rfl | hn2 : n = 1 ∨ 2 ≤ n := by omega
  · simpa using h
  · rw [aMap_eq_bPair hn2] at h; exact (mem_TSet_of_bPair_mem_TSet h).2

/-- Every element of `TSet` is either a constant `dConst n m` or a pair `bPair g₀ g₁` with
`g₀, g₁ ∈ TSet`. -/
theorem TSet_eq_dConst_or_bPair {g : BModel} (hg : g ∈ TSet) :
    (∃ (n : ℕ) (m : ℤ), g = dConst n m) ∨
      ∃ (g₀ g₁ : ↥TSet), g = bPair g₀.1 g₁.1 := by
  rcases mem_TSet_iff.mp hg with ⟨k, hk⟩
  have aux : ∀ {m : ℕ}, ∀ x ∈ TStage m,
      (∃ (n : ℕ) (r : ℤ), x = dConst n r) ∨
        ∃ (g₀ g₁ : ↥TSet), x = bPair g₀.1 g₁.1 := by
    intro m
    induction m with
    | zero => intro x hx; exact Or.inl (mem_TStage_zero.mp hx)
    | succ m ih =>
      intro x hx
      rcases mem_TStage_succ.mp hx with hm | ⟨w, hw, v, hv, rfl⟩ | ⟨r, w, hw, rfl⟩
      · exact ih x hm
      · exact Or.inr ⟨⟨w, TStage_subset_TSet m hw⟩, ⟨v, TStage_subset_TSet m hv⟩, rfl⟩
      · rw [rMap_eq_bPair]
        exact Or.inr ⟨⟨rMap (r - 1) w, rMap_mem_TSet _ (TStage_subset_TSet m hw)⟩,
          ⟨w, TStage_subset_TSet m hw⟩, rfl⟩
  exact aux g hk

/-- Rank $\mathsf{rk}(w) = \min \{n \in \omega : w \in \mathbb{T}_n\}$ for $w \in \mathbb{T}$. -/
noncomputable def tRank (w : ↥TSet) : ℕ :=
  @Nat.find (fun k ↦ w.1 ∈ TStage k) (Classical.decPred _) (mem_TSet_iff.mp w.2)

theorem mem_TStage_tRank (w : ↥TSet) : w.1 ∈ TStage (tRank w) :=
  @Nat.find_spec (fun k ↦ w.1 ∈ TStage k) (Classical.decPred _) (mem_TSet_iff.mp w.2)

theorem tRank_le_of_mem_TStage {w : ↥TSet} {k : ℕ} (hk : w.1 ∈ TStage k) : tRank w ≤ k :=
  @Nat.find_min' (fun k ↦ w.1 ∈ TStage k) (Classical.decPred _) (mem_TSet_iff.mp w.2) k hk

theorem tRank_dConst (n : ℕ) (m : ℤ) :
    tRank ⟨dConst n m, dConst_mem_TSet n m⟩ = 0 :=
  Nat.eq_zero_of_le_zero (tRank_le_of_mem_TStage (mem_TStage_zero.mpr ⟨n, m, rfl⟩))

/-- For any pair `bPair g₀ g₁ ∈ TSet`, the right child `g₁` has strictly smaller rank than the
pair. -/
theorem tRank_right_lt_of_bPair {g g₀ g₁ : ↥TSet} (heq : g.1 = bPair g₀.1 g₁.1) :
    tRank g₁ < tRank g := by
  have hmem := mem_TStage_tRank g
  rw [heq] at hmem
  rcases bPair_mem_TStage_elim hmem with ⟨hk, _, hg₁⟩
  have hle := tRank_le_of_mem_TStage (w := g₁) hg₁
  omega

/-- Stage-rank induction principle for `TSet`. -/
theorem TSet_induction {P : ↥TSet → Prop}
    (hconst : ∀ (n : ℕ) (m : ℤ), P ⟨dConst n m, dConst_mem_TSet n m⟩)
    (hpair : ∀ (w v : ↥TSet), P w → P v → P ⟨bPair w.1 v.1, bPair_mem_TSet w.2 v.2⟩)
    (hrmap : ∀ (m : ℤ) (w : ↥TSet), P w → P ⟨rMap m w.1, rMap_mem_TSet m w.2⟩)
    (x : ↥TSet) : P x := by
  have hstrong : ∀ k : ℕ, ∀ y : ↥TSet, tRank y ≤ k → P y := by
    intro k
    induction k with
    | zero =>
      intro y hy
      have hy0 : y.1 ∈ TStage 0 := TStage_mono hy (mem_TStage_tRank y)
      rcases mem_TStage_zero.mp hy0 with ⟨n, m, heq⟩
      have hy_eq : y = ⟨dConst n m, dConst_mem_TSet n m⟩ := Subtype.ext heq
      rw [hy_eq]; exact hconst n m
    | succ k ih =>
      intro y hy
      rcases lt_or_eq_of_le hy with hlt | heq
      · exact ih y (Nat.lt_succ_iff.mp hlt)
      · have hyk : y.1 ∈ TStage (k + 1) := heq ▸ mem_TStage_tRank y
        rcases mem_TStage_succ.mp hyk with hk | ⟨w, hw, v, hv, hpair_eq⟩ | ⟨m, w, hw, hrmap_eq⟩
        · exact ih y (tRank_le_of_mem_TStage hk)
        · have hy_eq : y = ⟨bPair w v, bPair_mem_TSet (TStage_subset_TSet k hw)
              (TStage_subset_TSet k hv)⟩ := Subtype.ext hpair_eq
          rw [hy_eq]
          exact hpair ⟨w, TStage_subset_TSet k hw⟩ ⟨v, TStage_subset_TSet k hv⟩
            (ih _ (tRank_le_of_mem_TStage hw)) (ih _ (tRank_le_of_mem_TStage hv))
        · have hy_eq : y = ⟨rMap m w, rMap_mem_TSet m (TStage_subset_TSet k hw)⟩ :=
            Subtype.ext hrmap_eq
          rw [hy_eq]
          exact hrmap m ⟨w, TStage_subset_TSet k hw⟩ (ih _ (tRank_le_of_mem_TStage hw))
  exact hstrong (tRank x) x le_rfl

/-! ### Operations `tSucc`, `tPred`, `tSuccZ`, and `tChi` on `↥TSet` -/

private noncomputable def tSplitPair (g : ↥TSet)
    (h : ¬ ∃ (n : ℕ) (m : ℤ), g.1 = dConst n m) : ↥TSet × ↥TSet :=
  let hp : ∃ (g₀ g₁ : ↥TSet), g.1 = bPair g₀.1 g₁.1 :=
    (TSet_eq_dConst_or_bPair g.2).resolve_left h
  (hp.choose, hp.choose_spec.choose)

private theorem tSplitPair_spec (g : ↥TSet)
    (h : ¬ ∃ (n : ℕ) (m : ℤ), g.1 = dConst n m) :
    g.1 = bPair (tSplitPair g h).1.1 (tSplitPair g h).2.1 :=
  ((TSet_eq_dConst_or_bPair g.2).resolve_left h).choose_spec.choose_spec

private theorem tSplitPair_bPair (g₀ g₁ : ↥TSet)
    (h : ¬ ∃ (n : ℕ) (m : ℤ),
      (⟨bPair g₀.1 g₁.1, bPair_mem_TSet g₀.2 g₁.2⟩ : ↥TSet).1 = dConst n m) :
    tSplitPair ⟨bPair g₀.1 g₁.1, bPair_mem_TSet g₀.2 g₁.2⟩ h = (g₀, g₁) := by
  have heq := tSplitPair_spec ⟨bPair g₀.1 g₁.1, bPair_mem_TSet g₀.2 g₁.2⟩ h
  rw [bPair_inj] at heq
  exact Prod.ext (Subtype.ext heq.1.symm) (Subtype.ext heq.2.symm)

private noncomputable def tSuccStep (g : ↥TSet)
    (rec : ∀ y : ↥TSet, tRank y < tRank g → ↥TSet) : ↥TSet :=
  @dite _ (∃ (n : ℕ) (m : ℤ), g.1 = dConst n m) (Classical.propDecidable _)
    (fun h ↦ ⟨dConst h.choose (h.choose_spec.choose + 1), dConst_mem_TSet _ _⟩)
    (fun h ↦
      ⟨bPair (tSplitPair g h).1.1
          (rec (tSplitPair g h).2 (tRank_right_lt_of_bPair (tSplitPair_spec g h))).1,
        bPair_mem_TSet (tSplitPair g h).1.2
          (rec (tSplitPair g h).2 (tRank_right_lt_of_bPair (tSplitPair_spec g h))).2⟩)

/-- Successor operation $\mathrm{S}^{\mathcal{M}}$ restricted to $\mathbb{T}$. -/
noncomputable def tSucc (g : ↥TSet) : ↥TSet :=
  (measure tRank).wf.fix tSuccStep g

@[simp]
theorem tSucc_dConst (n : ℕ) (m : ℤ) :
    tSucc ⟨dConst n m, dConst_mem_TSet n m⟩ = ⟨dConst n (m + 1), dConst_mem_TSet n (m + 1)⟩ := by
  rw [tSucc, WellFounded.fix_eq, tSuccStep]
  split_ifs with h
  · have heq : dConst n m = dConst h.choose h.choose_spec.choose := h.choose_spec.choose_spec
    rw [dConst_inj] at heq
    exact Subtype.ext (congrArg (dConst · _) heq.1.symm |>.trans (congrArg (dConst n) (by omega)))
  · exact absurd ⟨n, m, rfl⟩ h

@[simp]
theorem tSucc_bPair (g₀ g₁ : ↥TSet) :
    tSucc ⟨bPair g₀.1 g₁.1, bPair_mem_TSet g₀.2 g₁.2⟩ =
      ⟨bPair g₀.1 (tSucc g₁).1, bPair_mem_TSet g₀.2 (tSucc g₁).2⟩ := by
  rw [tSucc, WellFounded.fix_eq, tSuccStep]
  split_ifs with h
  · rcases h with ⟨n, m, heq⟩; exact absurd heq (bPair_ne_dConst g₀.1 g₁.1 n m)
  · apply Subtype.ext
    dsimp only
    rw [tSplitPair_bPair]
    rfl

@[simp]
theorem tSucc_rMap (m : ℤ) (v : ↥TSet) :
    tSucc ⟨rMap m v.1, rMap_mem_TSet m v.2⟩ =
      ⟨bPair (rMap (m - 1) v.1) (tSucc v).1,
        bPair_mem_TSet (rMap_mem_TSet (m - 1) v.2) (tSucc v).2⟩ := by
  have heq : (⟨rMap m v.1, rMap_mem_TSet m v.2⟩ : ↥TSet) =
      ⟨bPair (rMap (m - 1) v.1) v.1,
        bPair_mem_TSet (rMap_mem_TSet (m - 1) v.2) v.2⟩ :=
    Subtype.ext (rMap_eq_bPair m v.1)
  rw [heq]
  exact tSucc_bPair ⟨rMap (m - 1) v.1, rMap_mem_TSet (m - 1) v.2⟩ v

private noncomputable def tPredStep (g : ↥TSet)
    (rec : ∀ y : ↥TSet, tRank y < tRank g → ↥TSet) : ↥TSet :=
  @dite _ (∃ (n : ℕ) (m : ℤ), g.1 = dConst n m) (Classical.propDecidable _)
    (fun h ↦ ⟨dConst h.choose (h.choose_spec.choose - 1), dConst_mem_TSet _ _⟩)
    (fun h ↦
      ⟨bPair (tSplitPair g h).1.1
          (rec (tSplitPair g h).2 (tRank_right_lt_of_bPair (tSplitPair_spec g h))).1,
        bPair_mem_TSet (tSplitPair g h).1.2
          (rec (tSplitPair g h).2 (tRank_right_lt_of_bPair (tSplitPair_spec g h))).2⟩)

/-- Predecessor operation $\mathrm{P}^{\mathcal{M}}$ restricted to $\mathbb{T}$. -/
noncomputable def tPred (g : ↥TSet) : ↥TSet :=
  (measure tRank).wf.fix tPredStep g

@[simp]
theorem tPred_dConst (n : ℕ) (m : ℤ) :
    tPred ⟨dConst n m, dConst_mem_TSet n m⟩ = ⟨dConst n (m - 1), dConst_mem_TSet n (m - 1)⟩ := by
  rw [tPred, WellFounded.fix_eq, tPredStep]
  split_ifs with h
  · have heq : dConst n m = dConst h.choose h.choose_spec.choose := h.choose_spec.choose_spec
    rw [dConst_inj] at heq
    exact Subtype.ext (congrArg (dConst · _) heq.1.symm |>.trans (congrArg (dConst n) (by omega)))
  · exact absurd ⟨n, m, rfl⟩ h

@[simp]
theorem tPred_bPair (g₀ g₁ : ↥TSet) :
    tPred ⟨bPair g₀.1 g₁.1, bPair_mem_TSet g₀.2 g₁.2⟩ =
      ⟨bPair g₀.1 (tPred g₁).1, bPair_mem_TSet g₀.2 (tPred g₁).2⟩ := by
  rw [tPred, WellFounded.fix_eq, tPredStep]
  split_ifs with h
  · rcases h with ⟨n, m, heq⟩; exact absurd heq (bPair_ne_dConst g₀.1 g₁.1 n m)
  · apply Subtype.ext
    dsimp only
    rw [tSplitPair_bPair]
    rfl

@[simp]
theorem tPred_rMap (m : ℤ) (v : ↥TSet) :
    tPred ⟨rMap m v.1, rMap_mem_TSet m v.2⟩ =
      ⟨bPair (rMap (m - 1) v.1) (tPred v).1,
        bPair_mem_TSet (rMap_mem_TSet (m - 1) v.2) (tPred v).2⟩ := by
  have heq : (⟨rMap m v.1, rMap_mem_TSet m v.2⟩ : ↥TSet) =
      ⟨bPair (rMap (m - 1) v.1) v.1,
        bPair_mem_TSet (rMap_mem_TSet (m - 1) v.2) v.2⟩ :=
    Subtype.ext (rMap_eq_bPair m v.1)
  rw [heq]
  exact tPred_bPair ⟨rMap (m - 1) v.1, rMap_mem_TSet (m - 1) v.2⟩ v

private noncomputable def tChiStep (g : ↥TSet)
    (rec : ∀ y : ↥TSet, tRank y < tRank g → ℤ) : ℤ :=
  @dite _ (∃ (n : ℕ) (m : ℤ), g.1 = dConst n m) (Classical.propDecidable _)
    (fun h ↦ h.choose_spec.choose)
    (fun h ↦ rec (tSplitPair g h).2 (tRank_right_lt_of_bPair (tSplitPair_spec g h)))

/-- Right-leaf integer label $\chi : \mathbb{T} \to \mathbb{Z}$ (`cantor_robinson.tex`,
lines 1536–1544). -/
noncomputable def tChi (g : ↥TSet) : ℤ :=
  (measure tRank).wf.fix tChiStep g

@[simp]
theorem tChi_dConst (n : ℕ) (m : ℤ) :
    tChi ⟨dConst n m, dConst_mem_TSet n m⟩ = m := by
  rw [tChi, WellFounded.fix_eq, tChiStep]
  split_ifs with h
  · have heq : dConst n m = dConst h.choose h.choose_spec.choose := h.choose_spec.choose_spec
    rw [dConst_inj] at heq; exact heq.2.symm
  · exact absurd ⟨n, m, rfl⟩ h

@[simp]
theorem tChi_bPair (g₀ g₁ : ↥TSet) :
    tChi ⟨bPair g₀.1 g₁.1, bPair_mem_TSet g₀.2 g₁.2⟩ = tChi g₁ := by
  rw [tChi, WellFounded.fix_eq, tChiStep]
  split_ifs with h
  · rcases h with ⟨n, m, heq⟩; exact absurd heq (bPair_ne_dConst g₀.1 g₁.1 n m)
  · rw [tSplitPair_bPair]
    rfl

@[simp]
theorem tChi_rMap (m : ℤ) (v : ↥TSet) :
    tChi ⟨rMap m v.1, rMap_mem_TSet m v.2⟩ = tChi v := by
  have heq : (⟨rMap m v.1, rMap_mem_TSet m v.2⟩ : ↥TSet) =
      ⟨bPair (rMap (m - 1) v.1) v.1,
        bPair_mem_TSet (rMap_mem_TSet (m - 1) v.2) v.2⟩ :=
    Subtype.ext (rMap_eq_bPair m v.1)
  rw [heq]
  exact tChi_bPair ⟨rMap (m - 1) v.1, rMap_mem_TSet (m - 1) v.2⟩ v

private theorem tRank_induction {P : ↥TSet → Prop}
    (hconst : ∀ (n : ℕ) (m : ℤ), P ⟨dConst n m, dConst_mem_TSet n m⟩)
    (hstep : ∀ (g₀ g₁ : ↥TSet), P g₁ → P ⟨bPair g₀.1 g₁.1, bPair_mem_TSet g₀.2 g₁.2⟩)
    (g : ↥TSet) : P g := by
  have hstrong : ∀ k : ℕ, ∀ y : ↥TSet, tRank y ≤ k → P y := by
    intro k
    induction k with
    | zero =>
      intro y hy
      rcases mem_TStage_zero.mp (TStage_mono hy (mem_TStage_tRank y)) with ⟨n, m, heq⟩
      have hy_eq : y = ⟨dConst n m, dConst_mem_TSet n m⟩ := Subtype.ext heq
      rw [hy_eq]; exact hconst n m
    | succ k ih =>
      intro y hy
      rcases TSet_eq_dConst_or_bPair y.2 with ⟨n, m, heq⟩ | ⟨g₀, g₁, heq⟩
      · have hy_eq : y = ⟨dConst n m, dConst_mem_TSet n m⟩ := Subtype.ext heq
        rw [hy_eq]; exact hconst n m
      · have hy_eq : y = ⟨bPair g₀.1 g₁.1, bPair_mem_TSet g₀.2 g₁.2⟩ := Subtype.ext heq
        have hlt := tRank_right_lt_of_bPair (g := y) (g₀ := g₀) (g₁ := g₁) heq
        rw [hy_eq]
        exact hstep g₀ g₁ (ih g₁ (by omega))
  exact hstrong (tRank g) g le_rfl

@[simp]
theorem tSucc_tPred (g : ↥TSet) : tSucc (tPred g) = g := by
  refine @tRank_induction (fun x ↦ tSucc (tPred x) = x) (fun n m ↦ ?_) (fun g₀ g₁ ih ↦ ?_) g
  · simp [sub_add_cancel]
  · simp [ih]

@[simp]
theorem tPred_tSucc (g : ↥TSet) : tPred (tSucc g) = g := by
  refine @tRank_induction (fun x ↦ tPred (tSucc x) = x) (fun n m ↦ ?_) (fun g₀ g₁ ih ↦ ?_) g
  · simp
  · simp [ih]

theorem tSucc_injective : Function.Injective tSucc := fun g h eq ↦ by
  have := congrArg tPred eq
  simpa using this

@[simp]
theorem tSucc_inj {g h : ↥TSet} : tSucc g = tSucc h ↔ g = h :=
  tSucc_injective.eq_iff

theorem tPred_injective : Function.Injective tPred := fun g h eq ↦ by
  have := congrArg tSucc eq
  simpa using this

@[simp]
theorem tPred_inj {g h : ↥TSet} : tPred g = tPred h ↔ g = h :=
  tPred_injective.eq_iff

@[simp]
theorem tChi_tSucc (g : ↥TSet) : tChi (tSucc g) = tChi g + 1 := by
  refine @tRank_induction (fun x ↦ tChi (tSucc x) = tChi x + 1)
    (fun n m ↦ ?_) (fun g₀ g₁ ih ↦ ?_) g
  · simp
  · simp [ih]

@[simp]
theorem tChi_tPred (g : ↥TSet) : tChi (tPred g) = tChi g - 1 := by
  refine @tRank_induction (fun x ↦ tChi (tPred x) = tChi x - 1)
    (fun n m ↦ ?_) (fun g₀ g₁ ih ↦ ?_) g
  · simp
  · simp [ih]

theorem tSucc_iterate_ne_self {k : ℕ} (hk : 0 < k) (g : ↥TSet) :
    tSucc^[k] g ≠ g := by
  refine @tRank_induction (fun x ↦ tSucc^[k] x ≠ x) (fun n m hfix ↦ ?_) (fun g₀ g₁ ih hfix ↦ ?_) g
  · have hit : ∀ (j : ℕ) (r : ℤ),
        tSucc^[j] ⟨dConst n r, dConst_mem_TSet n r⟩ =
          ⟨dConst n (r + j), dConst_mem_TSet n (r + j)⟩ := by
      intro j
      induction j with
      | zero => intro r; simp
      | succ j ihj =>
        intro r
        rw [Function.iterate_succ_apply', ihj, tSucc_dConst, Nat.cast_succ, add_assoc]
    rw [hit k m, Subtype.ext_iff, dConst_inj] at hfix
    omega
  · have hit : ∀ (j : ℕ) (a b : ↥TSet),
        tSucc^[j] ⟨bPair a.1 b.1, bPair_mem_TSet a.2 b.2⟩ =
          ⟨bPair a.1 (tSucc^[j] b).1, bPair_mem_TSet a.2 (tSucc^[j] b).2⟩ := by
      intro j
      induction j with
      | zero => intro a b; rfl
      | succ j ihj =>
        intro a b
        rw [Function.iterate_succ_apply', ihj, tSucc_bPair, Function.iterate_succ_apply']
    rw [hit k g₀ g₁, Subtype.ext_iff, bPair_inj] at hfix
    exact ih (Subtype.ext hfix.2)

/-- Two-sided integer iterate $(\mathrm{S}^{\mathcal{M}})^m$ restricted to $\mathbb{T}$. -/
noncomputable def tSuccZ : ℤ → ↥TSet → ↥TSet
  | Int.ofNat k, g => tSucc^[k] g
  | Int.negSucc k, g => tPred^[k + 1] g

@[simp]
theorem tSuccZ_zero (g : ↥TSet) : tSuccZ 0 g = g := by
  change tSuccZ (Int.ofNat 0) g = g; rw [tSuccZ]; rfl

@[simp]
theorem tSuccZ_one (g : ↥TSet) : tSuccZ 1 g = tSucc g := by
  change tSuccZ (Int.ofNat 1) g = tSucc g; rw [tSuccZ]; rfl

@[simp]
theorem tSuccZ_neg_one (g : ↥TSet) : tSuccZ (-1) g = tPred g := by
  change tSuccZ (Int.negSucc 0) g = tPred g; rw [tSuccZ]; rfl

theorem tSuccZ_ofNat (k : ℕ) (g : ↥TSet) : tSuccZ (k : ℤ) g = tSucc^[k] g := by
  change tSuccZ (Int.ofNat k) g = tSucc^[k] g; rw [tSuccZ]

theorem tSuccZ_neg_ofNat (k : ℕ) (g : ↥TSet) : tSuccZ (-(k : ℤ)) g = tPred^[k] g := by
  cases k with
  | zero => simp
  | succ k =>
    change tSuccZ (Int.negSucc k) g = tPred^[k + 1] g
    rw [tSuccZ]

theorem tSuccZ_add_one (r : ℤ) (g : ↥TSet) : tSuccZ (r + 1) g = tSucc (tSuccZ r g) := by
  cases r with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, ← Nat.cast_succ, tSuccZ_ofNat, tSuccZ_ofNat]
    exact Function.iterate_succ_apply' tSucc k g
  | negSucc k =>
    cases k with
    | zero =>
      change tSuccZ 0 g = tSucc (tSuccZ (-1) g)
      simp
    | succ k =>
      have hsub : Int.negSucc (k + 1) + 1 = Int.negSucc k := by omega
      rw [hsub]
      change tSuccZ (Int.negSucc k) g = tSucc (tSuccZ (Int.negSucc (k + 1)) g)
      rw [tSuccZ, tSuccZ, Function.iterate_succ_apply' tPred (k + 1) g, tSucc_tPred]

theorem tSuccZ_sub_one (r : ℤ) (g : ↥TSet) : tSuccZ (r - 1) g = tPred (tSuccZ r g) := by
  have h := congrArg tPred (tSuccZ_add_one (r - 1) g)
  rw [sub_add_cancel, tPred_tSucc] at h
  exact h.symm

theorem tSuccZ_add (r s : ℤ) (g : ↥TSet) : tSuccZ (r + s) g = tSuccZ r (tSuccZ s g) := by
  induction r using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_right_comm, tSuccZ_add_one, tSuccZ_add_one, ih]
  | pred k ih =>
    rw [sub_add_eq_add_sub, tSuccZ_sub_one, tSuccZ_sub_one, ih]

theorem tSuccZ_injective (r : ℤ) : Function.Injective (tSuccZ r) := fun g h heq ↦ by
  have h' := congrArg (tSuccZ (-r)) heq
  rw [← tSuccZ_add, ← tSuccZ_add, neg_add_cancel, tSuccZ_zero, tSuccZ_zero] at h'
  exact h'

@[simp]
theorem tSuccZ_inj {r : ℤ} {g h : ↥TSet} : tSuccZ r g = tSuccZ r h ↔ g = h :=
  (tSuccZ_injective r).eq_iff

@[simp]
theorem tSuccZ_dConst (r : ℤ) (n : ℕ) (m : ℤ) :
    tSuccZ r ⟨dConst n m, dConst_mem_TSet n m⟩ =
      ⟨dConst n (m + r), dConst_mem_TSet n (m + r)⟩ := by
  induction r using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [tSuccZ_add_one, ih, tSucc_dConst]
    exact Subtype.ext (congrArg (dConst n) (add_assoc _ _ _))
  | pred k ih =>
    rw [tSuccZ_sub_one, ih, tPred_dConst]
    exact Subtype.ext (congrArg (dConst n) (by omega))

@[simp]
theorem tSuccZ_bPair (r : ℤ) (g₀ g₁ : ↥TSet) :
    tSuccZ r ⟨bPair g₀.1 g₁.1, bPair_mem_TSet g₀.2 g₁.2⟩ =
      ⟨bPair g₀.1 (tSuccZ r g₁).1, bPair_mem_TSet g₀.2 (tSuccZ r g₁).2⟩ := by
  induction r using Int.induction_on with
  | zero => simp
  | succ k ih => rw [tSuccZ_add_one, ih, tSucc_bPair, tSuccZ_add_one]
  | pred k ih => rw [tSuccZ_sub_one, ih, tPred_bPair, tSuccZ_sub_one]

@[simp]
theorem tSuccZ_rMap (r m : ℤ) (v : ↥TSet) :
    tSuccZ r ⟨rMap m v.1, rMap_mem_TSet m v.2⟩ =
      ⟨bPair (rMap (m - 1) v.1) (tSuccZ r v).1,
        bPair_mem_TSet (rMap_mem_TSet (m - 1) v.2) (tSuccZ r v).2⟩ := by
  have heq : (⟨rMap m v.1, rMap_mem_TSet m v.2⟩ : ↥TSet) =
      ⟨bPair (rMap (m - 1) v.1) v.1,
        bPair_mem_TSet (rMap_mem_TSet (m - 1) v.2) v.2⟩ :=
    Subtype.ext (rMap_eq_bPair m v.1)
  rw [heq]
  exact tSuccZ_bPair r ⟨rMap (m - 1) v.1, rMap_mem_TSet (m - 1) v.2⟩ v

@[simp]
theorem tChi_tSuccZ (r : ℤ) (g : ↥TSet) : tChi (tSuccZ r g) = tChi g + r := by
  induction r using Int.induction_on with
  | zero => simp
  | succ k ih => rw [tSuccZ_add_one, tChi_tSucc, ih, add_assoc]
  | pred k ih => rw [tSuccZ_sub_one, tChi_tPred, ih]; omega

theorem tSuccZ_ne_self {r : ℤ} (hr : r ≠ 0) (g : ↥TSet) : tSuccZ r g ≠ g := by
  cases r with
  | ofNat k =>
    cases k with
    | zero => exact absurd rfl hr
    | succ k =>
      rw [Int.ofNat_eq_natCast, tSuccZ_ofNat]
      exact tSucc_iterate_ne_self (Nat.succ_pos k) g
  | negSucc k =>
    intro h
    have h' := congrArg (tSuccZ (k + 1 : ℤ)) h
    rw [← tSuccZ_add] at h'
    have hzero : (k + 1 : ℤ) + Int.negSucc k = 0 := by omega
    have hpos : (k + 1 : ℤ) = ((k + 1 : ℕ) : ℤ) := rfl
    rw [hzero, tSuccZ_zero, hpos, tSuccZ_ofNat] at h'
    exact tSucc_iterate_ne_self (Nat.succ_pos k) g h'.symm

theorem tSuccZ_injective_exponent (g : ↥TSet) : Function.Injective (fun r : ℤ ↦ tSuccZ r g) := by
  intro r s hrs
  by_contra hne
  have hrs' := congrArg (tSuccZ (-s)) hrs
  rw [← tSuccZ_add, ← tSuccZ_add, neg_add_cancel, tSuccZ_zero] at hrs'
  exact tSuccZ_ne_self (sub_ne_zero.mpr hne) g (by rwa [neg_add_eq_sub] at hrs')

end Papers.arxiv_2509_15191
