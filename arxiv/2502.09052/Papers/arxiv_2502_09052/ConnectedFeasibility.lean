module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yair Caro, Balázs Patkós, Zsolt Tuza,
   "Bipartite Turán number of trees", arXiv:2502.09052, https://arxiv.org/abs/2502.09052.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Papers.arxiv_2502_09052.Defs
public import Papers.arxiv_2502_09052.Constructions

import Mathlib.Tactic.Linarith

/-!
# Connected Feasibility Criterion for Bipartite Turán Numbers

This module formalizes Proposition 1 of Caro, Patkós, and Tuza
(`arXiv:2502.09052`): for every `n ≥ 3` and every finite graph `F` without isolated vertices,
there exists a connected spanning `F`-free subgraph of `completeBipartiteGraph (Fin n) (Fin n)`
if and only if `F ∉ {K₂, 2K₂, P₃, P₃ ∪ K₂, P₄}`.

## Main declarations

- `Papers.arxiv_2502_09052.IsExcludedConnectedBipartite`: characterization of the excluded
  graphs `{K₂, 2K₂, P₃, P₃ ∪ K₂, P₄}` among graphs without isolated vertices.
- `Papers.arxiv_2502_09052.doubleStarSpanning`,
  `Papers.arxiv_2502_09052.spiderSpanning`: the spanning double star $D_{n-1, n-1}$ and
  spanning spider $S_{1, (n-1)*2}$ inside `completeBipartiteGraph (Fin n) (Fin n)`.
- `Papers.arxiv_2502_09052.isContained_of_isExcludedConnectedBipartite`: necessity direction.
- `Papers.arxiv_2502_09052.isExcludedConnectedBipartite_of_three_witnesses`: sufficiency
  direction via $C_{2n}$, $D_{n-1,n-1}$, and $S_{1,(n-1)*2}$.
- `Papers.arxiv_2502_09052.exists_connected_spanning_free_iff`: Proposition 1.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2502.09052`), Section 1.1 &
Section 2, Proposition 1.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Fintype SimpleGraph

namespace Papers.arxiv_2502_09052

/-! ### 1. Excluded Family and Spanning Witness Constructions -/

/-- The excluded family $\{K_2, 2K_2, P_3, P_3 \cup K_2, P_4\}$ of Proposition 1 characterized
among graphs without isolated vertices: either
`#F.edgeFinset ≤ 2` (`K₂`, `2K₂`, `P₃`, or the empty graph), or `F ≃g P₄`, or
`F ≃g P₃ ∪ K₂`. -/
def IsExcludedConnectedBipartite {W : Type*} [Fintype W] (F : SimpleGraph W)
    [DecidableRel F.Adj] : Prop :=
  #F.edgeFinset ≤ 2 ∨ Nonempty (F ≃g pathGraph 4) ∨
    Nonempty (F ≃g (pathGraph 3 ⊕g pathGraph 2))

/-- Spanning double star $D_{n-1, n-1}$ inside `completeBipartiteGraph (Fin n) (Fin n)`
(`1 ≤ n`): `.inl 0` is joined to all `.inr j` and `.inr 0` is joined to all `.inl i`. -/
def doubleStarSpanning (n : ℕ) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj
    | .inl i, .inr j => i.1 = 0 ∨ j.1 = 0
    | .inr j, .inl i => i.1 = 0 ∨ j.1 = 0
    | .inl _, .inl _ | .inr _, .inr _ => False
  symm.symm
    | .inl _, .inl _, h | .inr _, .inr _, h => h
    | .inl _, .inr _, h | .inr _, .inl _, h => h
  loopless.irrefl | .inl _ | .inr _ => id

@[simp, grind =] lemma doubleStarSpanning_adj_inl_inr (n : ℕ) (i j : Fin n) :
    (doubleStarSpanning n).Adj (.inl i) (.inr j) ↔ i.1 = 0 ∨ j.1 = 0 := Iff.rfl

@[simp, grind =] lemma doubleStarSpanning_adj_inr_inl (n : ℕ) (j i : Fin n) :
    (doubleStarSpanning n).Adj (.inr j) (.inl i) ↔ i.1 = 0 ∨ j.1 = 0 := Iff.rfl

@[simp, grind =] lemma doubleStarSpanning_adj_inl_inl (n : ℕ) (i j : Fin n) :
    (doubleStarSpanning n).Adj (.inl i) (.inl j) ↔ False := Iff.rfl

@[simp, grind =] lemma doubleStarSpanning_adj_inr_inr (n : ℕ) (i j : Fin n) :
    (doubleStarSpanning n).Adj (.inr i) (.inr j) ↔ False := Iff.rfl

/-- `doubleStarSpanning n` is a spanning subgraph of `completeBipartiteGraph (Fin n) (Fin n)`. -/
theorem doubleStarSpanning_le (n : ℕ) :
    doubleStarSpanning n ≤ completeBipartiteGraph (Fin n) (Fin n) := by
  intro u v hadj; rcases u with u | u <;> rcases v with v | v <;> simp at hadj ⊢

/-- `doubleStarSpanning n` is connected whenever `1 ≤ n`. -/
theorem connected_doubleStarSpanning {n : ℕ} (hn : 1 ≤ n) :
    (doubleStarSpanning n).Connected where
  preconnected := by
    let z0 : Fin n := ⟨0, hn⟩
    have hhub : (doubleStarSpanning n).Reachable (.inl z0) (.inr z0) :=
      Adj.reachable (by simp [z0])
    have hreach_inl : ∀ i : Fin n, (doubleStarSpanning n).Reachable (.inl z0) (.inl i) := fun i ↦
      hhub.trans (Adj.reachable (by simp [z0]))
    have hreach_inr : ∀ j : Fin n, (doubleStarSpanning n).Reachable (.inl z0) (.inr j) := fun j ↦
      Adj.reachable (by simp [z0])
    intro u v; rcases u with i | j <;> rcases v with i' | j'
    · exact (hreach_inl i).symm.trans (hreach_inl i')
    · exact (hreach_inl i).symm.trans (hreach_inr j')
    · exact (hreach_inr j).symm.trans (hreach_inl i')
    · exact (hreach_inr j).symm.trans (hreach_inr j')
  nonempty := ⟨.inl ⟨0, hn⟩⟩

/-- Spanning spider $S_{1, (n-1)*2}$ inside `completeBipartiteGraph (Fin n) (Fin n)` (`1 ≤ n`):
`.inl 0` is joined to every `.inr j`, and each `.inr j` (`1 ≤ j`) is joined to `.inl j`. -/
def spiderSpanning (n : ℕ) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj
    | .inl i, .inr j => i.1 = 0 ∨ (1 ≤ j.1 ∧ i.1 = j.1)
    | .inr j, .inl i => i.1 = 0 ∨ (1 ≤ j.1 ∧ i.1 = j.1)
    | .inl _, .inl _ | .inr _, .inr _ => False
  symm.symm
    | .inl _, .inl _, h | .inr _, .inr _, h => h
    | .inl _, .inr _, h | .inr _, .inl _, h => h
  loopless.irrefl | .inl _ | .inr _ => id

@[simp, grind =] lemma spiderSpanning_adj_inl_inr (n : ℕ) (i j : Fin n) :
    (spiderSpanning n).Adj (.inl i) (.inr j) ↔ i.1 = 0 ∨ (1 ≤ j.1 ∧ i.1 = j.1) := Iff.rfl

@[simp, grind =] lemma spiderSpanning_adj_inr_inl (n : ℕ) (j i : Fin n) :
    (spiderSpanning n).Adj (.inr j) (.inl i) ↔ i.1 = 0 ∨ (1 ≤ j.1 ∧ i.1 = j.1) := Iff.rfl

@[simp, grind =] lemma spiderSpanning_adj_inl_inl (n : ℕ) (i j : Fin n) :
    (spiderSpanning n).Adj (.inl i) (.inl j) ↔ False := Iff.rfl

@[simp, grind =] lemma spiderSpanning_adj_inr_inr (n : ℕ) (i j : Fin n) :
    (spiderSpanning n).Adj (.inr i) (.inr j) ↔ False := Iff.rfl

/-- `spiderSpanning n` is a spanning subgraph of `completeBipartiteGraph (Fin n) (Fin n)`. -/
theorem spiderSpanning_le (n : ℕ) :
    spiderSpanning n ≤ completeBipartiteGraph (Fin n) (Fin n) := by
  intro u v hadj; rcases u with u | u <;> rcases v with v | v <;> simp at hadj ⊢

/-- `spiderSpanning n` is connected whenever `1 ≤ n`. -/
theorem connected_spiderSpanning {n : ℕ} (hn : 1 ≤ n) :
    (spiderSpanning n).Connected where
  preconnected := by
    let z0 : Fin n := ⟨0, hn⟩
    have hreach_inr : ∀ j : Fin n, (spiderSpanning n).Reachable (.inl z0) (.inr j) := fun j ↦
      Adj.reachable (by simp [z0])
    have hreach_inl : ∀ i : Fin n, (spiderSpanning n).Reachable (.inl z0) (.inl i) := by
      intro i; rcases eq_or_ne i.1 0 with h0 | hne
      · have : i = z0 := Fin.ext h0; subst this; exact Reachable.refl _
      · exact (hreach_inr i).trans (Adj.reachable (by simp; omega))
    intro u v; rcases u with i | j <;> rcases v with i' | j'
    · exact (hreach_inl i).symm.trans (hreach_inl i')
    · exact (hreach_inl i).symm.trans (hreach_inr j')
    · exact (hreach_inr j).symm.trans (hreach_inl i')
    · exact (hreach_inr j).symm.trans (hreach_inr j')
  nonempty := ⟨.inl ⟨0, hn⟩⟩

/-- In `spiderSpanning n`, every `P₃` (`x - y - z` with `x ≠ z`) contains `.inl ⟨0, hn⟩`. -/
theorem spiderSpanning_path3_contains_hub {n : ℕ} (hn : 1 ≤ n)
    {x y z : Fin n ⊕ Fin n} (hxy : (spiderSpanning n).Adj x y)
    (hyz : (spiderSpanning n).Adj y z) (hxz : x ≠ z) :
    x = .inl ⟨0, hn⟩ ∨ y = .inl ⟨0, hn⟩ ∨ z = .inl ⟨0, hn⟩ := by
  rcases x with ix | jx <;> rcases y with iy | jy <;> rcases z with iz | jz <;>
    simp only [spiderSpanning_adj_inl_inr, spiderSpanning_adj_inr_inl,
      spiderSpanning_adj_inl_inl, spiderSpanning_adj_inr_inr] at hxy hyz
  · rcases hxy with h1 | ⟨_, h1⟩ <;> rcases hyz with h2 | ⟨_, h2⟩
    · left; congr 1; exact Fin.ext h1
    · left; congr 1; exact Fin.ext h1
    · right; right; congr 1; exact Fin.ext h2
    · exfalso; apply hxz; congr 1; exact Fin.ext (h1.trans h2.symm)
  · rcases hxy with h1 | ⟨_, h1⟩
    · right; left; congr 1; exact Fin.ext h1
    · rcases hyz with h2 | ⟨_, h2⟩
      · right; left; congr 1; exact Fin.ext h2
      · exfalso; apply hxz; congr 1; exact Fin.ext (h1.symm.trans h2)

/-! ### 2. Small Subgraph Embedding and Counting Helpers -/

private lemma path2_isContained {V : Type*} {G : SimpleGraph V}
    {v₀ v₁ : V} (h01 : G.Adj v₀ v₁) : pathGraph 2 ⊑ G := by
  have hne : v₀ ≠ v₁ := fun h ↦ G.loopless.irrefl _ (h ▸ h01)
  refine ⟨⟨⟨![v₀, v₁], fun {i j} hadj ↦ ?_⟩, fun i j h ↦ ?_⟩⟩
  · fin_cases i <;> fin_cases j <;> simp_all [pathGraph_adj, h01.symm]
  · fin_cases i <;> fin_cases j <;> simp_all

private lemma path3_isContained {V : Type*} {G : SimpleGraph V}
    {v₀ v₁ v₂ : V} (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h02 : v₀ ≠ v₂) :
    pathGraph 3 ⊑ G := by
  have h01' : v₀ ≠ v₁ := fun h ↦ G.loopless.irrefl _ (h ▸ h01)
  have h12' : v₁ ≠ v₂ := fun h ↦ G.loopless.irrefl _ (h ▸ h12)
  refine ⟨⟨⟨![v₀, v₁, v₂], fun {i j} hadj ↦ ?_⟩, fun i j h ↦ ?_⟩⟩
  · fin_cases i <;> fin_cases j <;> simp_all [pathGraph_adj, h01.symm, h12.symm]
  · fin_cases i <;> fin_cases j <;> simp_all

private lemma path4_isContained {V : Type*} {G : SimpleGraph V}
    {v₀ v₁ v₂ v₃ : V} (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h13 : v₁ ≠ v₃) :
    pathGraph 4 ⊑ G := by
  have h01' : v₀ ≠ v₁ := fun h ↦ G.loopless.irrefl _ (h ▸ h01)
  have h12' : v₁ ≠ v₂ := fun h ↦ G.loopless.irrefl _ (h ▸ h12)
  have h23' : v₂ ≠ v₃ := fun h ↦ G.loopless.irrefl _ (h ▸ h23)
  refine ⟨⟨⟨![v₀, v₁, v₂, v₃], fun {i j} hadj ↦ ?_⟩, fun i j h ↦ ?_⟩⟩
  · fin_cases i <;> fin_cases j <;> simp_all [pathGraph_adj, h01.symm, h12.symm, h23.symm]
  · fin_cases i <;> fin_cases j <;> simp_all

private lemma path3_sum_path2_isContained {V : Type*} {G : SimpleGraph V}
    {a c b x y : V} (hac : G.Adj a c) (hcb : G.Adj c b) (hxy : G.Adj x y)
    (hab : a ≠ b) (hax : a ≠ x) (hay : a ≠ y)
    (hcx : c ≠ x) (hcy : c ≠ y) (hbx : b ≠ x) (hby : b ≠ y) :
    (pathGraph 3 ⊕g pathGraph 2) ⊑ G := by
  have hac' : a ≠ c := fun h ↦ G.loopless.irrefl _ (h ▸ hac)
  have hcb' : c ≠ b := fun h ↦ G.loopless.irrefl _ (h ▸ hcb)
  have hxy' : x ≠ y := fun h ↦ G.loopless.irrefl _ (h ▸ hxy)
  let φ : Fin 3 ⊕ Fin 2 → V
    | .inl i => ![a, c, b] i
    | .inr j => ![x, y] j
  refine ⟨⟨⟨φ, fun {u v} hadj ↦ ?_⟩, fun u v h ↦ ?_⟩⟩
  · rcases u with i | j <;> rcases v with i' | j' <;> simp only [φ, sum_adj] at hadj ⊢
    · fin_cases i <;> fin_cases i' <;> simp_all [pathGraph_adj, hac.symm, hcb.symm]
    · fin_cases j <;> fin_cases j' <;> simp_all [pathGraph_adj, hxy.symm]
  · rcases u with i | j <;> rcases v with i' | j' <;> simp only [φ] at h
    · congr 1; fin_cases i <;> fin_cases i' <;> simp_all
    · fin_cases i <;> fin_cases j' <;> simp_all
    · fin_cases j <;> fin_cases i' <;> simp_all
    · congr 1; fin_cases j <;> fin_cases j' <;> simp_all

private noncomputable def iso_path4 {W : Type*} {F : SimpleGraph W} {x₁ w₁ w₂ x₂ : W}
    (h1 : F.Adj x₁ w₁) (h2 : F.Adj w₁ w₂) (h3 : F.Adj w₂ x₂)
    (n13 : ¬ F.Adj x₁ w₂) (n14 : ¬ F.Adj x₁ x₂) (n24 : ¬ F.Adj w₁ x₂)
    (d12 : x₁ ≠ w₁) (d13 : x₁ ≠ w₂) (d14 : x₁ ≠ x₂)
    (d23 : w₁ ≠ w₂) (d24 : w₁ ≠ x₂) (d34 : w₂ ≠ x₂)
    (hall : ∀ w : W, w = x₁ ∨ w = w₁ ∨ w = w₂ ∨ w = x₂) :
    F ≃g pathGraph 4 := by
  classical
  have n31 : ¬ F.Adj w₂ x₁ := fun h ↦ n13 h.symm
  have n41 : ¬ F.Adj x₂ x₁ := fun h ↦ n14 h.symm
  have n42 : ¬ F.Adj x₂ w₁ := fun h ↦ n24 h.symm
  let f : Fin 4 → W := ![x₁, w₁, w₂, x₂]
  have hf_inj : Function.Injective f := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp_all [f]
  have hf_surj : Function.Surjective f := by
    intro w; rcases hall w with rfl | rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  have hadj_iff : ∀ i j : Fin 4, F.Adj (f i) (f j) ↔ (pathGraph 4).Adj i j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp_all [f, pathGraph_adj, h1.symm, h2.symm, h3.symm]
  let e := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  refine ⟨e.symm, ?_⟩
  intro u v
  obtain ⟨i, rfl⟩ := hf_surj u
  obtain ⟨j, rfl⟩ := hf_surj v
  change (pathGraph 4).Adj (e.symm (e i)) (e.symm (e j)) ↔ F.Adj (f i) (f j)
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact (hadj_iff i j).symm

private noncomputable def iso_path3_sum_path2 {W : Type*} {F : SimpleGraph W} {a₁ c₁ b₁ c₂ y₂ : W}
    (h1 : F.Adj c₁ a₁) (h2 : F.Adj c₁ b₁) (h3 : F.Adj c₂ y₂)
    (nab : ¬ F.Adj a₁ b₁) (nc12 : ¬ F.Adj c₁ c₂) (ncy : ¬ F.Adj c₁ y₂)
    (nac2 : ¬ F.Adj a₁ c₂) (nbc2 : ¬ F.Adj b₁ c₂)
    (nay : ¬ F.Adj a₁ y₂) (nby : ¬ F.Adj b₁ y₂)
    (da1 : a₁ ≠ c₁) (db1 : b₁ ≠ c₁) (dab : a₁ ≠ b₁)
    (da2 : a₁ ≠ c₂) (db2 : b₁ ≠ c₂) (day : a₁ ≠ y₂) (dby : b₁ ≠ y₂)
    (dc12 : c₁ ≠ c₂) (dy1 : y₂ ≠ c₁) (dy2 : y₂ ≠ c₂)
    (hall : ∀ w : W, w = a₁ ∨ w = c₁ ∨ w = b₁ ∨ w = c₂ ∨ w = y₂) :
    F ≃g (pathGraph 3 ⊕g pathGraph 2) := by
  classical
  have nab' : ¬ F.Adj b₁ a₁ := fun h ↦ nab h.symm
  have nc21 : ¬ F.Adj c₂ c₁ := fun h ↦ nc12 h.symm
  have nyc1 : ¬ F.Adj y₂ c₁ := fun h ↦ ncy h.symm
  have nc2a : ¬ F.Adj c₂ a₁ := fun h ↦ nac2 h.symm
  have nc2b : ¬ F.Adj c₂ b₁ := fun h ↦ nbc2 h.symm
  have nya : ¬ F.Adj y₂ a₁ := fun h ↦ nay h.symm
  have nyb : ¬ F.Adj y₂ b₁ := fun h ↦ nby h.symm
  let f : Fin 3 ⊕ Fin 2 → W
    | .inl i => ![a₁, c₁, b₁] i
    | .inr j => ![c₂, y₂] j
  have hf_inj : Function.Injective f := by
    intro u v h
    rcases u with i | j <;> rcases v with i' | j' <;> simp only [f] at h
    · congr 1; fin_cases i <;> fin_cases i' <;> simp_all
    · fin_cases i <;> fin_cases j' <;> simp_all [Ne.symm]
    · fin_cases j <;> fin_cases i' <;> simp_all [Ne.symm]
    · congr 1; fin_cases j <;> fin_cases j' <;> simp_all
  have hf_surj : Function.Surjective f := by
    intro w; rcases hall w with rfl | rfl | rfl | rfl | rfl
    exacts [⟨.inl 0, rfl⟩, ⟨.inl 1, rfl⟩, ⟨.inl 2, rfl⟩, ⟨.inr 0, rfl⟩, ⟨.inr 1, rfl⟩]
  have hadj_iff : ∀ u v : Fin 3 ⊕ Fin 2,
      F.Adj (f u) (f v) ↔ (pathGraph 3 ⊕g pathGraph 2).Adj u v := by
    intro u v
    rcases u with i | j <;> rcases v with i' | j' <;> simp only [f, sum_adj]
    · fin_cases i <;> fin_cases i' <;> dsimp only <;>
        simp_all [pathGraph_adj, h1.symm, h2.symm]
    · fin_cases i <;> fin_cases j' <;> dsimp only <;> simp_all
    · fin_cases j <;> fin_cases i' <;> dsimp only <;> simp_all
    · fin_cases j <;> fin_cases j' <;> dsimp only <;>
        simp_all [pathGraph_adj, h3.symm]
  let e := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  refine ⟨e.symm, ?_⟩
  intro u v
  obtain ⟨a, rfl⟩ := hf_surj u
  obtain ⟨b, rfl⟩ := hf_surj v
  change (pathGraph 3 ⊕g pathGraph 2).Adj (e.symm (e a)) (e.symm (e b)) ↔ F.Adj (f a) (f b)
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact (hadj_iff a b).symm

private lemma has_neighbor_of_degree_pos {W : Type*} [Fintype W] {F : SimpleGraph W}
    [DecidableRel F.Adj] (h_iso : ∀ w : W, 0 < F.degree w) (w : W) : ∃ z : W, F.Adj w z := by
  have hd := h_iso w; rw [← card_neighborFinset_eq_degree] at hd
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hd; rw [mem_neighborFinset] at hz; exact ⟨z, hz⟩

private lemma card_sdiff_singleton_of_mem {α : Type*} [DecidableEq α] (s : Finset α) {x : α}
    (hx : x ∈ s) : #(s \ {x}) = #s - 1 := by
  rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hx), Finset.card_singleton]

private lemma card_subset_le_add_of_two_centers {V : Type*}
    {S : Finset (Sym2 V)} {c₁ c₂ : V} {N₁ N₂ : Finset V}
    (hcov : ∀ e ∈ S, (∃ z ∈ N₁, e = s(c₁, z)) ∨ (∃ z ∈ N₂, e = s(c₂, z))) :
    #S ≤ #N₁ + #N₂ := by
  classical
  have hsub : S ⊆ N₁.image (fun z ↦ s(c₁, z)) ∪ N₂.image (fun z ↦ s(c₂, z)) := by
    intro e he; rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    rcases hcov e he with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
    · exact Or.inl ⟨z, hz, rfl⟩
    · exact Or.inr ⟨z, hz, rfl⟩
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le))

/-! ### 3. Necessity and Sufficiency for Proposition 1 -/

/-- Every connected spanning subgraph `G ≤ completeBipartiteGraph (Fin n) (Fin n)` (`3 ≤ n`)
contains every graph `F` without isolated vertices satisfying `IsExcludedConnectedBipartite F`. -/
theorem isContained_of_isExcludedConnectedBipartite {W : Type*} [Fintype W]
    {F : SimpleGraph W} [DecidableRel F.Adj] (h_iso : ∀ w : W, 0 < F.degree w)
    (hexcl : IsExcludedConnectedBipartite F) {n : ℕ} (hn : 3 ≤ n)
    {G : SimpleGraph (Fin n ⊕ Fin n)} (h_le : G ≤ completeBipartiteGraph (Fin n) (Fin n))
    (h_conn : G.Connected) :
    F ⊑ G := by
  classical
  have hedge_ge : 5 ≤ #G.edgeFinset := by
    have h1 := h_conn.card_vert_le_card_edgeSet_add_one
    have h2 : Nat.card G.edgeSet = #G.edgeFinset := by
      simp only [G.edgeFinset_card, Nat.card_eq_fintype_card]
    rw [Nat.card_sum, Nat.card_fin, h2] at h1; omega
  have hdeg_le : ∀ x : Fin n ⊕ Fin n, G.degree x ≤ n := by
    intro x; rw [← card_neighborFinset_eq_degree]
    rcases x with i | j
    · have hsub : G.neighborFinset (.inl i) ⊆
          (univ : Finset (Fin n)).map Function.Embedding.inr := by
        intro y hy; rw [mem_neighborFinset] at hy
        have hcb := h_le hy; rcases y with _ | _ <;> simp at hcb ⊢
      simpa using Finset.card_le_card hsub
    · have hsub : G.neighborFinset (.inr j) ⊆
          (univ : Finset (Fin n)).map Function.Embedding.inl := by
        intro y hy; rw [mem_neighborFinset] at hy
        have hcb := h_le hy; rcases y with _ | _ <;> simp at hcb ⊢
      simpa using Finset.card_le_card hsub
  have hdeg_pos : ∀ x : Fin n ⊕ Fin n, 1 ≤ G.degree x := by
    intro x
    obtain ⟨y, hy⟩ := @exists_ne (Fin n ⊕ Fin n)
      (Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)) x
    obtain ⟨p⟩ := h_conn.preconnected x y
    cases p with
    | nil => exact absurd rfl hy
    | @cons _ z _ hadj _ =>
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨z, (mem_neighborFinset _ _ _).mpr hadj⟩
  have hex_deg2 : ∃ v : Fin n ⊕ Fin n, 2 ≤ G.degree v := by
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < #G.edgeFinset)
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeFinset] at he
      have huv : u ≠ v := fun h ↦ G.loopless.irrefl _ (h ▸ he)
      have hex_w : ∃ w : Fin n ⊕ Fin n, w ∉ ({u, v} : Finset (Fin n ⊕ Fin n)) := by
        by_contra hall; push Not at hall
        have hc := Finset.card_le_card (fun x _ ↦ hall x : (univ : Finset (Fin n ⊕ Fin n)) ⊆ {u, v})
        have h2 : #({u, v} : Finset (Fin n ⊕ Fin n)) ≤ 2 :=
          (Finset.card_insert_le u {v}).trans (by simp)
        simp only [card_univ, Fintype.card_sum, Fintype.card_fin] at hc; omega
      obtain ⟨w, hw⟩ := hex_w
      obtain ⟨p⟩ := h_conn.preconnected w u
      have hwalk : ∀ {a b : Fin n ⊕ Fin n}, G.Walk a b →
          a ∉ ({u, v} : Finset (Fin n ⊕ Fin n)) → b ∈ ({u, v} : Finset (Fin n ⊕ Fin n)) →
          ∃ c : Fin n ⊕ Fin n, 2 ≤ G.degree c := by
        intro a b q
        induction q with
        | nil => intro ha hb; exact absurd hb ha
        | @cons a b c hab _ ih =>
          intro ha hb_end
          by_cases hb : b ∈ ({u, v} : Finset (Fin n ⊕ Fin n))
          · refine ⟨b, ?_⟩
            rw [← card_neighborFinset_eq_degree]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hb with hbu | hbv
            · subst hbu
              have hsub : ({a, v} : Finset (Fin n ⊕ Fin n)) ⊆ G.neighborFinset b := by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl
                exacts [(mem_neighborFinset _ _ _).mpr hab.symm, (mem_neighborFinset _ _ _).mpr he]
              have hav : a ≠ v := fun h ↦ ha (by simp [h])
              exact (Finset.card_pair hav).symm.trans_le (Finset.card_le_card hsub)
            · subst hbv
              have hsub : ({a, u} : Finset (Fin n ⊕ Fin n)) ⊆ G.neighborFinset b := by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl
                exacts [(mem_neighborFinset _ _ _).mpr hab.symm,
                  (mem_neighborFinset _ _ _).mpr he.symm]
              have hau : a ≠ u := fun h ↦ ha (by simp [h])
              exact (Finset.card_pair hau).symm.trans_le (Finset.card_le_card hsub)
          · exact ih hb hb_end
      exact hwalk p hw (by simp)
  have hp2 : pathGraph 2 ⊑ G := by
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < #G.edgeFinset)
    induction e using Sym2.ind with | _ u v => exact path2_isContained (mem_edgeFinset.mp he)
  have hp3 : pathGraph 3 ⊑ G := by
    obtain ⟨v, hv⟩ := hex_deg2; rw [← card_neighborFinset_eq_degree] at hv
    obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := Finset.one_lt_card.mp hv
    rw [mem_neighborFinset] at hu₁ hu₂
    exact path3_isContained hu₁.symm hu₂ hne
  have hp4 : pathGraph 4 ⊑ G := by
    by_contra hno4
    obtain ⟨v, hv⟩ := hex_deg2; rw [← card_neighborFinset_eq_degree] at hv
    obtain ⟨u₁, hu₁, u₂, hu₂, hne12⟩ := Finset.one_lt_card.mp hv
    rw [mem_neighborFinset] at hu₁ hu₂
    have hnb_deg1 : ∀ u, G.Adj v u → ∀ z, G.Adj u z → z = v := by
      intro u hvu z huz; by_contra hzv
      have hsame_side : ∀ w, G.Adj v w → z ≠ w := by
        rintro w hvw rfl; have h1 := h_le hvu; have h2 := h_le huz; have h3 := h_le hvw
        rcases v with _ | _ <;> rcases u with _ | _ <;> rcases z with _ | _ <;> simp at h1 h2 h3
      by_cases hu_eq : u = u₁
      · subst hu_eq; exact hno4 (path4_isContained hu₂.symm hvu huz hne12.symm
          (Ne.symm (hsame_side u₂ hu₂)) (Ne.symm hzv))
      · exact hno4 (path4_isContained hu₁.symm hvu huz (Ne.symm hu_eq)
          (Ne.symm (hsame_side u₁ hu₁)) (Ne.symm hzv))
    have hall_sub : (univ : Finset (Fin n ⊕ Fin n)) ⊆ insert v (G.neighborFinset v) := by
      intro x _; obtain ⟨p⟩ := h_conn.preconnected v x
      have hrev : ∀ {a b : Fin n ⊕ Fin n}, G.Walk a b → b = v →
          a ∈ insert v (G.neighborFinset v) := by
        intro a b q
        induction q with
        | nil => rintro rfl; exact Finset.mem_insert_self _ _
        | @cons y z w hyz _ ih =>
          rintro rfl
          rcases Finset.mem_insert.mp (ih rfl) with rfl | hz
          · exact Finset.mem_insert_of_mem ((mem_neighborFinset _ _ _).mpr hyz.symm)
          · rw [mem_neighborFinset] at hz
            rw [hnb_deg1 z hz y hyz.symm]; exact Finset.mem_insert_self _ _
      exact hrev p.reverse rfl
    have hcard := Finset.card_le_card hall_sub
    have hnb_le := hdeg_le v; rw [← card_neighborFinset_eq_degree] at hnb_le
    have := Finset.card_insert_le v (G.neighborFinset v)
    simp only [card_univ, Fintype.card_sum, Fintype.card_fin] at hcard; omega
  have hp3k2 : (pathGraph 3 ⊕g pathGraph 2) ⊑ G := by
    obtain ⟨f4⟩ := hp4
    let v₀ := f4 0; let v₁ := f4 1; let v₂ := f4 2; let v₃ := f4 3
    have h01 : G.Adj v₀ v₁ := f4.toHom.map_adj (by simp [pathGraph_adj])
    have h12 : G.Adj v₁ v₂ := f4.toHom.map_adj (by simp [pathGraph_adj])
    have h23 : G.Adj v₂ v₃ := f4.toHom.map_adj (by simp [pathGraph_adj])
    have n01 : v₀ ≠ v₁ := fun h ↦ by have h' := f4.injective h; revert h'; decide
    have n02 : v₀ ≠ v₂ := fun h ↦ by have h' := f4.injective h; revert h'; decide
    have n03 : v₀ ≠ v₃ := fun h ↦ by have h' := f4.injective h; revert h'; decide
    have n12 : v₁ ≠ v₂ := fun h ↦ by have h' := f4.injective h; revert h'; decide
    have n13 : v₁ ≠ v₃ := fun h ↦ by have h' := f4.injective h; revert h'; decide
    have n23 : v₂ ≠ v₃ := fun h ↦ by have h' := f4.injective h; revert h'; decide
    have hex_x : ∃ x : Fin n ⊕ Fin n, x ∉ ({v₀, v₁, v₂, v₃} : Finset (Fin n ⊕ Fin n)) := by
      by_contra hall; push Not at hall
      have hsub : (univ : Finset (Fin n ⊕ Fin n)) ⊆ {v₀, v₁, v₂, v₃} := fun x _ ↦ hall x
      have hc := Finset.card_le_card hsub
      have h4le : #({v₀, v₁, v₂, v₃} : Finset (Fin n ⊕ Fin n)) ≤ 4 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
            ((Finset.card_insert_le _ _).trans (by simp)))))
      simp only [card_univ, Fintype.card_sum, Fintype.card_fin] at hc; omega
    obtain ⟨x, hx⟩ := hex_x
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    obtain ⟨hx0, hx1, hx2, hx3⟩ := hx
    obtain ⟨y, hy⟩ := Finset.card_pos.mp
      (by have := hdeg_pos x; rw [← card_neighborFinset_eq_degree] at this; exact this)
    rw [mem_neighborFinset] at hy
    have hxy : x ≠ y := fun h ↦ G.loopless.irrefl _ (h ▸ hy)
    by_cases hy0 : y = v₀
    · subst hy0; exact path3_sum_path2_isContained hy h01 h23 hx1 hx2 hx3 n02 n03 n12 n13
    · by_cases hy1 : y = v₁
      · subst hy1; exact path3_sum_path2_isContained hy h01.symm h23 hx0 hx2 hx3 n12 n13 n02 n03
      · by_cases hy2 : y = v₂
        · subst hy2
          exact path3_sum_path2_isContained h23.symm hy.symm h01 (fun h ↦ hx3 h.symm)
            n03.symm n13.symm n02.symm n12.symm hx0 hx1
        · by_cases hy3 : y = v₃
          · subst hy3
            exact path3_sum_path2_isContained h23 hy.symm h01 (fun h ↦ hx2 h.symm)
              n02.symm n12.symm n03.symm n13.symm hx0 hx1
          · exact path3_sum_path2_isContained h01 h12 hy n02
              (fun h ↦ hx0 h.symm) (fun h ↦ hy0 h.symm)
              (fun h ↦ hx1 h.symm) (fun h ↦ hy1 h.symm)
              (fun h ↦ hx2 h.symm) (fun h ↦ hy2 h.symm)
  rcases hexcl with hle2 | h4 | h32
  · interval_cases hcnt : #F.edgeFinset
    · have hemp : IsEmpty W := ⟨fun w ↦ by
        obtain ⟨z, hz⟩ := has_neighbor_of_degree_pos h_iso w
        have hmem : s(w, z) ∈ F.edgeFinset := mem_edgeFinset.mpr hz
        rw [Finset.card_eq_zero.mp hcnt] at hmem; exact Finset.notMem_empty _ hmem⟩
      exact ⟨⟨⟨IsEmpty.elim hemp, fun {x} ↦ IsEmpty.elim hemp x⟩, fun x ↦ IsEmpty.elim hemp x⟩⟩
    · obtain ⟨e, he⟩ := Finset.card_eq_one.mp hcnt
      induction e using Sym2.ind with
      | _ u v =>
        have huv : F.Adj u v := mem_edgeFinset.mp (he ▸ Finset.mem_singleton_self _)
        have hne_uv : u ≠ v := fun h ↦ F.loopless.irrefl _ (h ▸ huv)
        have hall_uv : ∀ w : W, w = u ∨ w = v := by
          intro w; obtain ⟨z, hz⟩ := has_neighbor_of_degree_pos h_iso w
          have hmem : s(w, z) ∈ F.edgeFinset := mem_edgeFinset.mpr hz
          rw [he, Finset.mem_singleton, Sym2.eq_iff] at hmem
          rcases hmem with ⟨h1, _⟩ | ⟨h2, _⟩ <;> [exact Or.inl h1; exact Or.inr h2]
        obtain ⟨f⟩ := hp2
        let φ : W → Fin n ⊕ Fin n := fun w ↦ if w = u then f ⟨0, by omega⟩ else f ⟨1, by omega⟩
        have hφu : φ u = f ⟨0, by omega⟩ := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
        have hφv : φ v = f ⟨1, by omega⟩ := by simp only [φ, hne_uv.symm, ↓reduceIte]
        refine ⟨⟨⟨φ, fun {w₁ w₂} hadj ↦ ?_⟩, fun w₁ w₂ h ↦ ?_⟩⟩
        · have hmem : s(w₁, w₂) ∈ F.edgeFinset := mem_edgeFinset.mpr hadj
          rw [he, Finset.mem_singleton, Sym2.eq_iff] at hmem
          rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hφu, hφv]; exact f.toHom.map_adj (by simp [pathGraph_adj])
          · rw [hφv, hφu]; exact f.toHom.map_adj (by simp [pathGraph_adj])
        · change φ w₁ = φ w₂ at h
          rcases hall_uv w₁ with rfl | rfl <;> rcases hall_uv w₂ with rfl | rfl
          · rfl
          · rw [hφu, hφv] at h
            exact absurd (congrArg Fin.val (f.injective h)) (by dsimp; omega)
          · rw [hφv, hφu] at h
            exact absurd (congrArg Fin.val (f.injective h)) (by dsimp; omega)
          · rfl
    · obtain ⟨e₁, e₂, hne12, he⟩ := Finset.card_eq_two.mp hcnt
      induction e₁ using Sym2.ind with
      | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with
        | _ u₂ v₂ =>
          have hadj1 : F.Adj u₁ v₁ := mem_edgeFinset.mp (he ▸ Finset.mem_insert_self _ _)
          have hadj2 : F.Adj u₂ v₂ :=
            mem_edgeFinset.mp (he ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          have hne_u1v1 : u₁ ≠ v₁ := fun h ↦ F.loopless.irrefl _ (h ▸ hadj1)
          have hne_u2v2 : u₂ ≠ v₂ := fun h ↦ F.loopless.irrefl _ (h ▸ hadj2)
          have hall_verts : ∀ w : W, w = u₁ ∨ w = v₁ ∨ w = u₂ ∨ w = v₂ := by
            intro w; obtain ⟨z, hz⟩ := has_neighbor_of_degree_pos h_iso w
            have hmem : s(w, z) ∈ F.edgeFinset := mem_edgeFinset.mpr hz
            rw [he, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, Sym2.eq_iff] at hmem
            rcases hmem with (⟨rfl, _⟩ | ⟨_, rfl⟩) | (⟨rfl, _⟩ | ⟨_, rfl⟩) <;> tauto
          by_cases hshare : ({u₁, v₁} : Finset W) ∩ {u₂, v₂} = ∅
          · obtain ⟨g1, hg1⟩ := Finset.card_pos.mp (by omega : 0 < #G.edgeFinset)
            induction g1 using Sym2.ind with
            | _ a₁ b₁ =>
              rw [mem_edgeFinset] at hg1
              have hne_ab1 : a₁ ≠ b₁ := fun h ↦ G.loopless.irrefl _ (h ▸ hg1)
              have hex_two_edges : ∃ a₁' b₁' a₂' b₂' : Fin n ⊕ Fin n,
                  G.Adj a₁' b₁' ∧ G.Adj a₂' b₂' ∧
                  a₂' ≠ a₁' ∧ a₂' ≠ b₁' ∧ b₂' ≠ a₁' ∧ b₂' ≠ b₁' := by
                by_cases hdisj_e : ∃ a₂ b₂ : Fin n ⊕ Fin n, G.Adj a₂ b₂ ∧
                    a₂ ≠ a₁ ∧ a₂ ≠ b₁ ∧ b₂ ≠ a₁ ∧ b₂ ≠ b₁
                · obtain ⟨a₂, b₂, hg2, ha21, ha2b1, hb2a1, hb2b1⟩ := hdisj_e
                  exact ⟨a₁, b₁, a₂, b₂, hg1, hg2, ha21, ha2b1, hb2a1, hb2b1⟩
                · push Not at hdisj_e
                  have hdeg2_of_cover : ∀ x y : Fin n ⊕ Fin n, G.Adj x y →
                      (∀ u v, G.Adj u v → u ≠ x → u ≠ y → v ≠ x → v ≠ y → False) →
                      2 ≤ G.degree x := by
                    intro x y hxy hcov_xy
                    by_contra hlt; push Not at hlt
                    rw [← card_neighborFinset_eq_degree] at hlt
                    have hsub_y : G.neighborFinset x ⊆ {y} := by
                      intro z hz; rw [mem_neighborFinset] at hz; rw [Finset.mem_singleton]
                      by_contra hzy
                      have h2 : 2 ≤ #(G.neighborFinset x) := by
                        have hsub2 : ({y, z} : Finset (Fin n ⊕ Fin n)) ⊆ G.neighborFinset x := by
                          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                          rcases hw with rfl | rfl
                          exacts [(mem_neighborFinset _ _ _).mpr hxy,
                            (mem_neighborFinset _ _ _).mpr hz]
                        exact (Finset.card_pair (Ne.symm hzy)).symm.trans_le
                          (Finset.card_le_card hsub2)
                      omega
                    have hex_same : ∃ w : Fin n ⊕ Fin n, w ≠ y ∧ ∀ z, G.Adj w z → z ≠ y := by
                      rcases y with i₀ | j₀
                      · let i₁ : Fin n := if i₀.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
                        have hi1_ne : i₁ ≠ i₀ := by
                          intro h; have h' := congrArg Fin.val h; dsimp [i₁] at h'
                          split_ifs at h' with h0
                          · dsimp only at h'; omega
                          · dsimp only at h'; omega
                        refine ⟨.inl i₁, fun h ↦ hi1_ne (Sum.inl.inj h), ?_⟩
                        rintro z hadj rfl
                        have hcb := h_le hadj; simp at hcb
                      · let j₁ : Fin n := if j₀.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
                        have hj1_ne : j₁ ≠ j₀ := by
                          intro h; have h' := congrArg Fin.val h; dsimp [j₁] at h'
                          split_ifs at h' with h0
                          · dsimp only at h'; omega
                          · dsimp only at h'; omega
                        refine ⟨.inr j₁, fun h ↦ hj1_ne (Sum.inr.inj h), ?_⟩
                        rintro z hadj rfl
                        have hcb := h_le hadj; simp at hcb
                    obtain ⟨w, hwy, hno_y⟩ := hex_same
                    obtain ⟨z, hz⟩ := Finset.card_pos.mp
                      (by
                        have := hdeg_pos w
                        rw [← card_neighborFinset_eq_degree] at this
                        exact this)
                    rw [mem_neighborFinset] at hz
                    have hzy : z ≠ y := hno_y z hz
                    have hwx : w ≠ x := by
                      rintro rfl
                      exact hzy (Finset.mem_singleton.mp
                        (hsub_y ((mem_neighborFinset _ _ _).mpr hz)))
                    have hzx : z = x := by
                      by_contra hzx; exact hcov_xy w z hz hwx hwy hzx hzy
                    subst hzx
                    exact hwy (Finset.mem_singleton.mp
                      (hsub_y ((mem_neighborFinset _ _ _).mpr hz.symm)))
                  have hda : 2 ≤ G.degree a₁ := hdeg2_of_cover a₁ b₁ hg1
                    fun u v huv h1 h2 h3 h4 ↦ h4 (hdisj_e u v huv h1 h2 h3)
                  have hdb : 2 ≤ G.degree b₁ := hdeg2_of_cover b₁ a₁ hg1.symm
                    fun u v huv h1 h2 h3 h4 ↦ h3 (hdisj_e u v huv h2 h1 h4)
                  have hda' : 2 ≤ #(G.neighborFinset a₁) := by
                    convert hda; rw [card_neighborFinset_eq_degree]
                  have hdb' : 2 ≤ #(G.neighborFinset b₁) := by
                    convert hdb; rw [card_neighborFinset_eq_degree]
                  have hsub_a : 1 ≤ #(G.neighborFinset a₁ \ {b₁}) := by
                    have := Finset.le_card_sdiff {b₁} (G.neighborFinset a₁); simp at this; omega
                  have hsub_b : 1 ≤ #(G.neighborFinset b₁ \ {a₁}) := by
                    have := Finset.le_card_sdiff {a₁} (G.neighborFinset b₁); simp at this; omega
                  obtain ⟨z₁, hz₁⟩ := Finset.card_pos.mp hsub_a
                  obtain ⟨z₂, hz₂⟩ := Finset.card_pos.mp hsub_b
                  rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_singleton] at hz₁ hz₂
                  have hz1_ne_z2 : z₁ ≠ z₂ := by
                    rintro rfl
                    have h1' := h_le hg1; have h2' := h_le hz₁.1; have h3' := h_le hz₂.1
                    rcases a₁ with _ | _ <;> rcases b₁ with _ | _ <;> rcases z₁ with _ | _ <;>
                      simp at h1' h2' h3'
                  exact ⟨a₁, z₁, b₁, z₂, hz₁.1, hz₂.1, hne_ab1.symm,
                    (fun h ↦ hz₁.2 h.symm), hz₂.2, hz1_ne_z2.symm⟩
              obtain ⟨a₁', b₁', a₂', b₂', hg1', hg2', ha21, ha2b1, hb2a1, hb2b1⟩ := hex_two_edges
              have hne_ab1' : a₁' ≠ b₁' := fun h ↦ G.loopless.irrefl _ (h ▸ hg1')
              have hne_ab2' : a₂' ≠ b₂' := fun h ↦ G.loopless.irrefl _ (h ▸ hg2')
              have hdisj_pt : ∀ x ∈ ({u₁, v₁} : Finset W), ∀ y ∈ ({u₂, v₂} : Finset W), x ≠ y := by
                intro x hx y hy hxy
                have : x ∈ ({u₁, v₁} : Finset W) ∩ {u₂, v₂} :=
                  Finset.mem_inter.mpr ⟨hx, hxy ▸ hy⟩
                rw [hshare] at this; exact Finset.notMem_empty _ this
              have hu1_u2 := hdisj_pt u₁ (by simp) u₂ (by simp)
              have hu1_v2 := hdisj_pt u₁ (by simp) v₂ (by simp)
              have hv1_u2 := hdisj_pt v₁ (by simp) u₂ (by simp)
              have hv1_v2 := hdisj_pt v₁ (by simp) v₂ (by simp)
              let φ : W → Fin n ⊕ Fin n := fun w ↦
                if w = u₁ then a₁' else if w = v₁ then b₁' else if w = u₂ then a₂' else b₂'
              have hφ1 : φ u₁ = a₁' := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
              have hφ2 : φ v₁ = b₁' := by simp only [φ, hne_u1v1.symm, ↓reduceIte]
              have hφ3 : φ u₂ = a₂' := by
                simp only [φ, hu1_u2.symm, hv1_u2.symm, ↓reduceIte]
              have hφ4 : φ v₂ = b₂' := by
                simp only [φ, hu1_v2.symm, hv1_v2.symm, hne_u2v2.symm, ↓reduceIte]
              refine ⟨⟨⟨φ, fun {w₁ w₂} hadj ↦ ?_⟩, fun w₁ w₂ h ↦ ?_⟩⟩
              · have hmem : s(w₁, w₂) ∈ F.edgeFinset := mem_edgeFinset.mpr hadj
                rw [he, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, Sym2.eq_iff] at hmem
                rcases hmem with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                · rw [hφ1, hφ2]; exact hg1'
                · rw [hφ2, hφ1]; exact hg1'.symm
                · rw [hφ3, hφ4]; exact hg2'
                · rw [hφ4, hφ3]; exact hg2'.symm
              · change φ w₁ = φ w₂ at h
                rcases hall_verts w₁ with rfl | rfl | rfl | rfl <;>
                  rcases hall_verts w₂ with rfl | rfl | rfl | rfl <;>
                  first | rfl |
                  ((try rw [hφ1] at h); (try rw [hφ2] at h);
                   (try rw [hφ3] at h); (try rw [hφ4] at h);
                   first | exact absurd h ha21 | exact absurd h ha2b1 |
                     exact absurd h hb2a1 | exact absurd h hb2b1 |
                     exact absurd h hne_ab1' | exact absurd h hne_ab2' |
                     exact absurd h ha21.symm | exact absurd h ha2b1.symm |
                     exact absurd h hb2a1.symm | exact absurd h hb2b1.symm |
                     exact absurd h hne_ab1'.symm | exact absurd h hne_ab2'.symm)
          · rw [Finset.eq_empty_iff_forall_notMem] at hshare; push Not at hshare
            obtain ⟨c, hc⟩ := hshare
            rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
              Finset.mem_insert, Finset.mem_singleton] at hc
            have hstar : ∃ (c a b : W), a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ F.Adj a c ∧ F.Adj c b ∧
                ∀ w : W, w = a ∨ w = c ∨ w = b := by
              rcases hc with ⟨hc1 | hc1, hc2 | hc2⟩ <;> subst hc1 hc2
              · exact ⟨c, v₁, v₂, fun h ↦ hne12 (by subst h; rfl),
                  hne_u1v1.symm, hne_u2v2.symm, hadj1.symm, hadj2,
                  fun w ↦ by rcases hall_verts w with rfl | rfl | rfl | rfl <;> tauto⟩
              · exact ⟨c, v₁, u₂, fun h ↦ hne12 (by subst h; exact Sym2.eq_swap),
                  hne_u1v1.symm, hne_u2v2, hadj1.symm, hadj2.symm,
                  fun w ↦ by rcases hall_verts w with rfl | rfl | rfl | rfl <;> tauto⟩
              · exact ⟨c, u₁, v₂, fun h ↦ hne12 (by subst h; exact Sym2.eq_swap),
                  hne_u1v1, hne_u2v2.symm, hadj1, hadj2,
                  fun w ↦ by rcases hall_verts w with rfl | rfl | rfl | rfl <;> tauto⟩
              · exact ⟨c, u₁, u₂, fun h ↦ hne12 (by subst h; rfl),
                  hne_u1v1, hne_u2v2, hadj1, hadj2.symm,
                  fun w ↦ by rcases hall_verts w with rfl | rfl | rfl | rfl <;> tauto⟩
            obtain ⟨c, a, b, hab, hac, hbc, hadj_ac, hadj_cb, hall_cab⟩ := hstar
            have he' : F.edgeFinset = {s(a, c), s(c, b)} := by
              refine (Finset.eq_of_subset_of_card_le (fun e he_m ↦ ?_) ?_).symm
              · simp only [Finset.mem_insert, Finset.mem_singleton] at he_m
                rcases he_m with rfl | rfl
                exacts [mem_edgeFinset.mpr hadj_ac, mem_edgeFinset.mpr hadj_cb]
              · have hne_ac_cb : s(a, c) ≠ s(c, b) := by
                  rw [ne_eq, Sym2.eq_iff]; rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
                  exacts [hac rfl, hab rfl]
                rw [hcnt, Finset.card_pair hne_ac_cb]
            obtain ⟨f⟩ := hp3
            let φ : W → Fin n ⊕ Fin n := fun w ↦
              if w = a then f 0 else if w = c then f 1 else f 2
            have hφa : φ a = f 0 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
            have hφc : φ c = f 1 := by simp only [φ, hac.symm, ↓reduceIte]
            have hφb : φ b = f 2 := by simp only [φ, hab.symm, hbc, ↓reduceIte]
            refine ⟨⟨⟨φ, fun {w₁ w₂} hadj ↦ ?_⟩, fun w₁ w₂ h ↦ ?_⟩⟩
            · have hmem : s(w₁, w₂) ∈ F.edgeFinset := mem_edgeFinset.mpr hadj
              rw [he', Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, Sym2.eq_iff] at hmem
              rcases hmem with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · rw [hφa, hφc]; exact f.toHom.map_adj (by simp [pathGraph_adj])
              · rw [hφc, hφa]; exact f.toHom.map_adj (by simp [pathGraph_adj])
              · rw [hφc, hφb]; exact f.toHom.map_adj (by simp [pathGraph_adj])
              · rw [hφb, hφc]; exact f.toHom.map_adj (by simp [pathGraph_adj])
            · change φ w₁ = φ w₂ at h
              rcases hall_cab w₁ with rfl | rfl | rfl <;>
                rcases hall_cab w₂ with rfl | rfl | rfl <;>
                first | rfl |
                ((try rw [hφa] at h); (try rw [hφc] at h); (try rw [hφb] at h);
                 exact absurd (f.injective h) (by decide))
  · obtain ⟨e4⟩ := h4; exact hp4.trans' ⟨e4.toCopy⟩
  · obtain ⟨e32⟩ := h32; exact hp3k2.trans' ⟨e32.toCopy⟩

/-- If `F` has no isolated vertices and embeds into `C_{2n}` (`circulantBipartiteGraph n 2`),
`D_{n-1,n-1}` (`doubleStarSpanning n`), and `S_{1,(n-1)*2}` (`spiderSpanning n`) for some
`3 ≤ n`, then `IsExcludedConnectedBipartite F`. -/
theorem isExcludedConnectedBipartite_of_three_witnesses {W : Type*} [Fintype W]
    {F : SimpleGraph W} [DecidableRel F.Adj] (h_iso : ∀ w : W, 0 < F.degree w)
    {n : ℕ} (hn : 3 ≤ n)
    (hC : F ⊑ circulantBipartiteGraph n 2)
    (hD : F ⊑ doubleStarSpanning n)
    (hS : F ⊑ spiderSpanning n) :
    IsExcludedConnectedBipartite F := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hdegF : ∀ w : W, F.degree w ≤ 2 := by
    intro w; obtain ⟨fC⟩ := hC
    have hle : F.degree w ≤ (circulantBipartiteGraph n 2).degree (fC w) := by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      have hsub : (F.neighborFinset w).map fC.toEmbedding ⊆
          (circulantBipartiteGraph n 2).neighborFinset (fC w) := by
        intro x hx; obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
        rw [mem_neighborFinset] at hy ⊢; exact fC.toHom.map_adj hy
      simpa using Finset.card_le_card hsub
    rwa [degree_circulantBipartiteGraph (by omega) (fC w)] at hle
  obtain ⟨fD⟩ := hD
  let z0 : Fin n := ⟨0, hn1⟩
  let hubs := univ.filter fun w : W ↦ fD.toHom w = .inl z0 ∨ fD.toHom w = .inr z0
  have hhubs_card : #hubs ≤ 2 := by
    have hsub : hubs.image fD.toHom ⊆ ({.inl z0, .inr z0} : Finset (Fin n ⊕ Fin n)) := by
      intro x hx; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
      simp only [hubs, mem_filter, mem_univ, true_and, SimpleGraph.Copy.coe_toHom] at hw
      simp [hw]
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ fD.injective] at h1
    have h2 : #({.inl z0, .inr z0} : Finset (Fin n ⊕ Fin n)) ≤ 2 :=
      (Finset.card_insert_le _ _).trans (by simp)
    omega
  have hedge_hub : ∀ u v : W, F.Adj u v → u ∈ hubs ∨ v ∈ hubs := by
    intro u v hadj; have hadjD := fD.toHom.map_adj hadj
    simp only [hubs, mem_filter, mem_univ, true_and]
    rcases hfu : fD.toHom u with iu | ju <;> rcases hfv : fD.toHom v with iv | jv <;>
      simp only [hfu, hfv, doubleStarSpanning_adj_inl_inr, doubleStarSpanning_adj_inr_inl,
        doubleStarSpanning_adj_inl_inl, doubleStarSpanning_adj_inr_inr] at hadjD
    · rcases hadjD with h1 | h2
      · have hi0 : iu = z0 := Fin.ext h1
        left; left; exact congrArg Sum.inl hi0
      · have hj0 : jv = z0 := Fin.ext h2
        right; right; exact congrArg Sum.inr hj0
    · rcases hadjD with h1 | h2
      · have hi0 : iv = z0 := Fin.ext h1
        right; left; exact congrArg Sum.inl hi0
      · have hj0 : ju = z0 := Fin.ext h2
        left; right; exact congrArg Sum.inr hj0
  have hedge_le : #F.edgeFinset ≤ ∑ w ∈ hubs, F.degree w := by
    have hsub : F.edgeFinset ⊆
        hubs.biUnion (fun w ↦ (F.neighborFinset w).image (fun z ↦ s(w, z))) := by
      intro e he; induction e using Sym2.ind with
      | _ u v =>
        rw [mem_edgeFinset] at he; rw [Finset.mem_biUnion]
        rcases hedge_hub u v he with hu | hv
        · exact ⟨u, hu, Finset.mem_image.mpr ⟨v, (mem_neighborFinset _ _ _).mpr he, rfl⟩⟩
        · exact ⟨v, hv, Finset.mem_image.mpr
            ⟨u, (mem_neighborFinset _ _ _).mpr he.symm, Sym2.eq_swap⟩⟩
    calc #F.edgeFinset ≤ #(hubs.biUnion (fun w ↦ (F.neighborFinset w).image (fun z ↦ s(w, z)))) :=
          Finset.card_le_card hsub
      _ ≤ ∑ w ∈ hubs, #((F.neighborFinset w).image (fun z ↦ s(w, z))) := Finset.card_biUnion_le
      _ ≤ ∑ w ∈ hubs, #(F.neighborFinset w) := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
      _ = ∑ w ∈ hubs, F.degree w := by simp_rw [card_neighborFinset_eq_degree]
  have hsum_hubs : ∑ w ∈ hubs, F.degree w ≤ 2 * #hubs := by
    calc ∑ w ∈ hubs, F.degree w ≤ ∑ _ ∈ hubs, 2 := Finset.sum_le_sum fun w _ ↦ hdegF w
      _ = 2 * #hubs := by simp [Nat.mul_comm]
  by_cases he2 : #F.edgeFinset ≤ 2
  · exact Or.inl he2
  · have hhubs_eq2 : #hubs = 2 := by omega
    obtain ⟨w₁, w₂, hw12, hhubs_pair⟩ := Finset.card_eq_two.mp hhubs_eq2
    rw [hhubs_pair, Finset.sum_pair hw12] at hedge_le
    have hw1_mem : w₁ ∈ hubs := by simp [hhubs_pair]
    have hw2_mem : w₂ ∈ hubs := by simp [hhubs_pair]
    simp only [hubs, mem_filter, mem_univ, true_and] at hw1_mem hw2_mem
    have h12_opp : (fD.toHom w₁ = .inl z0 ∧ fD.toHom w₂ = .inr z0) ∨
        (fD.toHom w₁ = .inr z0 ∧ fD.toHom w₂ = .inl z0) := by
      rcases hw1_mem with h1 | h1 <;> rcases hw2_mem with h2 | h2 <;>
        first | exact absurd (fD.injective (h1.trans h2.symm)) hw12 | exact Or.inl ⟨h1, h2⟩ |
          exact Or.inr ⟨h1, h2⟩
    have hdisj_nb : Disjoint (F.neighborFinset w₁) (F.neighborFinset w₂) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; rw [mem_neighborFinset] at hx1 hx2
      have h1 := fD.toHom.map_adj hx1; have h2 := fD.toHom.map_adj hx2
      rcases h12_opp with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> rw [h1'] at h1 <;> rw [h2'] at h2 <;>
        rcases ffx : fD.toHom x with ix | jx <;> simp [ffx] at h1 h2
    have hnonhub_deg1 : ∀ x : W, x ≠ w₁ → x ≠ w₂ → F.degree x = 1 := by
      intro x hx1 hx2; obtain ⟨y, hy⟩ := has_neighbor_of_degree_pos h_iso x
      have hy_hub : y = w₁ ∨ y = w₂ := by
        have h := hedge_hub x y hy
        simp only [hhubs_pair, Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with (rfl | rfl) | (rfl | rfl)
        exacts [absurd rfl hx1, absurd rfl hx2, Or.inl rfl, Or.inr rfl]
      have hsub : F.neighborFinset x ⊆ {y} := by
        intro z hz; rw [mem_neighborFinset] at hz; rw [Finset.mem_singleton]
        have hz_hub : z = w₁ ∨ z = w₂ := by
          have h := hedge_hub x z hz
          simp only [hhubs_pair, Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with (rfl | rfl) | (rfl | rfl)
          exacts [absurd rfl hx1, absurd rfl hx2, Or.inl rfl, Or.inr rfl]
        rcases hy_hub with rfl | rfl <;> rcases hz_hub with rfl | rfl <;> first | rfl |
          exact absurd ((mem_neighborFinset _ _ _).mpr hz.symm)
            (Finset.disjoint_left.mp hdisj_nb ((mem_neighborFinset _ _ _).mpr hy.symm)) |
          exact absurd ((mem_neighborFinset _ _ _).mpr hy.symm)
            (Finset.disjoint_left.mp hdisj_nb ((mem_neighborFinset _ _ _).mpr hz.symm))
      rw [← card_neighborFinset_eq_degree]; have hle1 := Finset.card_le_card hsub
      have hpos := h_iso x; rw [← card_neighborFinset_eq_degree] at hpos
      simp only [Finset.card_singleton] at hle1; omega
    have hadj_sum_le : F.Adj w₁ w₂ → #F.edgeFinset + 1 ≤ F.degree w₁ + F.degree w₂ := by
      intro hadj12
      have hle_u := card_subset_le_add_of_two_centers (S := F.edgeFinset \ {s(w₁, w₂)})
        (c₁ := w₁) (c₂ := w₂)
        (N₁ := F.neighborFinset w₁ \ {w₂}) (N₂ := F.neighborFinset w₂ \ {w₁}) fun e he ↦ by
          rw [Finset.mem_sdiff, Finset.mem_singleton] at he
          induction e using Sym2.ind with
          | _ u v =>
            rw [mem_edgeFinset] at he
            rcases hedge_hub u v he.1 with hu | hv
            · simp only [hhubs_pair, Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl
              · exact Or.inl ⟨v, Finset.mem_sdiff.mpr ⟨(mem_neighborFinset _ _ _).mpr he.1,
                  Finset.mem_singleton.not.mpr fun h ↦ he.2 (by subst h; rfl)⟩, rfl⟩
              · exact Or.inr ⟨v, Finset.mem_sdiff.mpr ⟨(mem_neighborFinset _ _ _).mpr he.1,
                  Finset.mem_singleton.not.mpr fun h ↦ he.2 (by subst h; exact Sym2.eq_swap)⟩, rfl⟩
            · simp only [hhubs_pair, Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl
              · exact Or.inl ⟨u, Finset.mem_sdiff.mpr ⟨(mem_neighborFinset _ _ _).mpr he.1.symm,
                  Finset.mem_singleton.not.mpr fun h ↦ he.2 (by subst h; exact Sym2.eq_swap)⟩,
                  Sym2.eq_swap⟩
              · exact Or.inr ⟨u, Finset.mem_sdiff.mpr ⟨(mem_neighborFinset _ _ _).mpr he.1.symm,
                  Finset.mem_singleton.not.mpr fun h ↦ he.2 (by subst h; rfl)⟩, Sym2.eq_swap⟩
      have hadj12_mem : s(w₁, w₂) ∈ F.edgeFinset := by rw [mem_edgeFinset]; exact hadj12
      have hcard_sdiff := card_sdiff_singleton_of_mem F.edgeFinset hadj12_mem
      have hs1 := card_sdiff_singleton_of_mem (F.neighborFinset w₁)
        ((mem_neighborFinset _ _ _).mpr hadj12)
      have hs2 := card_sdiff_singleton_of_mem (F.neighborFinset w₂)
        ((mem_neighborFinset _ _ _).mpr hadj12.symm)
      rw [card_neighborFinset_eq_degree] at hs1 hs2
      have hpos1 := h_iso w₁; have hpos2 := h_iso w₂; omega
    have he34 : #F.edgeFinset = 3 ∨ #F.edgeFinset = 4 := by
      have := hdegF w₁; have := hdegF w₂; omega
    rcases he34 with he3 | he4
    · by_cases hadj12 : F.Adj w₁ w₂
      · have hsum4 := hadj_sum_le hadj12
        have hd1 : F.degree w₁ = 2 := by have := hdegF w₁; have := hdegF w₂; omega
        have hd2 : F.degree w₂ = 2 := by have := hdegF w₁; have := hdegF w₂; omega
        have hs1 : #(F.neighborFinset w₁ \ {w₂}) = 1 := by
          rw [card_sdiff_singleton_of_mem _ ((mem_neighborFinset _ _ _).mpr hadj12),
            card_neighborFinset_eq_degree, hd1]
        have hs2 : #(F.neighborFinset w₂ \ {w₁}) = 1 := by
          rw [card_sdiff_singleton_of_mem _ ((mem_neighborFinset _ _ _).mpr hadj12.symm),
            card_neighborFinset_eq_degree, hd2]
        obtain ⟨x₁, hx1⟩ := Finset.card_eq_one.mp hs1
        obtain ⟨x₂, hx2⟩ := Finset.card_eq_one.mp hs2
        have hx1_mem : x₁ ∈ F.neighborFinset w₁ \ {w₂} := by simp [hx1]
        have hx2_mem : x₂ ∈ F.neighborFinset w₂ \ {w₁} := by simp [hx2]
        rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_singleton] at hx1_mem hx2_mem
        have hx1_w1 : x₁ ≠ w₁ := fun h ↦ F.loopless.irrefl _ (h ▸ hx1_mem.1)
        have hx2_w2 : x₂ ≠ w₂ := fun h ↦ F.loopless.irrefl _ (h ▸ hx2_mem.1)
        have hx1_x2 : x₁ ≠ x₂ := fun h ↦ Finset.disjoint_left.mp hdisj_nb
          ((mem_neighborFinset _ _ _).mpr hx1_mem.1)
          ((mem_neighborFinset _ _ _).mpr (h ▸ hx2_mem.1))
        have hall4 : ∀ w : W, w = x₁ ∨ w = w₁ ∨ w = w₂ ∨ w = x₂ := by
          intro w; by_cases hw1 : w = w₁
          · exact Or.inr (Or.inl hw1)
          · by_cases hw2 : w = w₂
            · exact Or.inr (Or.inr (Or.inl hw2))
            · obtain ⟨y, hy⟩ := has_neighbor_of_degree_pos h_iso w
              rcases hedge_hub w y hy with hw_h | hy_h
              · simp only [hhubs_pair, Finset.mem_insert, Finset.mem_singleton] at hw_h
                rcases hw_h with h1 | h2 <;> [exact absurd h1 hw1; exact absurd h2 hw2]
              · simp only [hhubs_pair, Finset.mem_insert, Finset.mem_singleton] at hy_h
                rcases hy_h with h1 | h2
                · have hmem : w ∈ F.neighborFinset w₁ \ {w₂} :=
                    Finset.mem_sdiff.mpr ⟨(mem_neighborFinset _ _ _).mpr (h1 ▸ hy.symm),
                      Finset.mem_singleton.not.mpr hw2⟩
                  rw [hx1, Finset.mem_singleton] at hmem; exact Or.inl hmem
                · have hmem : w ∈ F.neighborFinset w₂ \ {w₁} :=
                    Finset.mem_sdiff.mpr ⟨(mem_neighborFinset _ _ _).mpr (h2 ▸ hy.symm),
                      Finset.mem_singleton.not.mpr hw1⟩
                  rw [hx2, Finset.mem_singleton] at hmem; exact Or.inr (Or.inr (Or.inr hmem))
        have hno_x1_w2 : ¬ F.Adj x₁ w₂ := fun h ↦ Finset.disjoint_left.mp hdisj_nb
          ((mem_neighborFinset _ _ _).mpr hx1_mem.1) ((mem_neighborFinset _ _ _).mpr h.symm)
        have hno_w1_x2 : ¬ F.Adj w₁ x₂ := fun h ↦ Finset.disjoint_left.mp hdisj_nb
          ((mem_neighborFinset _ _ _).mpr h) ((mem_neighborFinset _ _ _).mpr hx2_mem.1)
        have hno_x1_x2 : ¬ F.Adj x₁ x₂ := by
          intro h; have hsub : ({w₁, x₂} : Finset W) ⊆ F.neighborFinset x₁ := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact (mem_neighborFinset _ _ _).mpr hx1_mem.1.symm
            · exact (mem_neighborFinset _ _ _).mpr h
          have hc := Finset.card_le_card hsub
          rw [Finset.card_pair (Ne.symm hx2_mem.2), card_neighborFinset_eq_degree,
            hnonhub_deg1 x₁ hx1_w1 hx1_mem.2] at hc; omega
        refine Or.inr (Or.inl ⟨iso_path4 hx1_mem.1.symm hadj12 hx2_mem.1
          hno_x1_w2 hno_x1_x2 hno_w1_x2 hx1_w1 hx1_mem.2 hx1_x2
          hw12 (Ne.symm hx2_mem.2) (Ne.symm hx2_w2) hall4⟩)
      · have hsum3 : F.degree w₁ + F.degree w₂ = 3 := by
          have hdisj_e : Disjoint
              ((F.neighborFinset w₁).image (fun z ↦ s(w₁, z)))
              ((F.neighborFinset w₂).image (fun z ↦ s(w₂, z))) := by
            rw [Finset.disjoint_left]; intro e he1 he2
            obtain ⟨z₁, hz₁, rfl⟩ := Finset.mem_image.mp he1
            obtain ⟨z₂, hz₂, heq⟩ := Finset.mem_image.mp he2
            rw [mem_neighborFinset] at hz₁ hz₂
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            exacts [hw12 rfl, hadj12 hz₂.symm]
          have heq_e : F.edgeFinset =
              ((F.neighborFinset w₁).image (fun z ↦ s(w₁, z))) ∪
              ((F.neighborFinset w₂).image (fun z ↦ s(w₂, z))) := by
            ext e; induction e using Sym2.ind with
            | _ u v =>
              simp only [mem_edgeFinset, Finset.mem_union, Finset.mem_image, mem_neighborFinset]
              refine ⟨fun hadj ↦ ?_, ?_⟩
              · rcases hedge_hub u v hadj with hu | hv
                · simp only [hhubs_pair, Finset.mem_insert, Finset.mem_singleton] at hu
                  rcases hu with rfl | rfl
                  exacts [Or.inl ⟨v, hadj, rfl⟩, Or.inr ⟨v, hadj, rfl⟩]
                · simp only [hhubs_pair, Finset.mem_insert, Finset.mem_singleton] at hv
                  rcases hv with rfl | rfl
                  exacts [Or.inl ⟨u, hadj.symm, Sym2.eq_swap⟩, Or.inr ⟨u, hadj.symm, Sym2.eq_swap⟩]
              · rintro (⟨z, hz, heq⟩ | ⟨z, hz, heq⟩) <;>
                  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                  first | exact hz | exact hz.symm
          have hinj_s : ∀ c : W, Function.Injective (fun z : W ↦ s(c, z)) := fun _ _ _ h ↦
            (Sym2.eq_iff.mp h).elim (fun h' ↦ h'.2) (fun h' ↦ h'.2.trans h'.1)
          have hcard_e := congrArg Finset.card heq_e
          rw [Finset.card_union_of_disjoint hdisj_e, Finset.card_image_of_injective _ (hinj_s w₁),
            Finset.card_image_of_injective _ (hinj_s w₂),
            card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, he3] at hcard_e
          exact hcard_e.symm
        have hcov : ∀ u v : W, F.Adj u v → u = w₁ ∨ u = w₂ ∨ v = w₁ ∨ v = w₂ := by
          intro u v hadj; have h := hedge_hub u v hadj
          simp only [hhubs_pair, Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with (rfl | rfl) | (rfl | rfl) <;> simp
        suffices h_asym : ∀ (c₁ c₂ : W), c₁ ≠ c₂ → ¬ F.Adj c₁ c₂ →
            (∀ u v : W, F.Adj u v → u = c₁ ∨ u = c₂ ∨ v = c₁ ∨ v = c₂) →
            Disjoint (F.neighborFinset c₁) (F.neighborFinset c₂) →
            F.degree c₁ = 2 → F.degree c₂ = 1 → Nonempty (F ≃g (pathGraph 3 ⊕g pathGraph 2)) by
          have hcases : (F.degree w₁ = 2 ∧ F.degree w₂ = 1) ∨
              (F.degree w₁ = 1 ∧ F.degree w₂ = 2) := by
            have := hdegF w₁; have := hdegF w₂; omega
          rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr (Or.inr (h_asym w₁ w₂ hw12 hadj12 hcov hdisj_nb h1 h2))
          · refine Or.inr (Or.inr (h_asym w₂ w₁ hw12.symm (fun h ↦ hadj12 h.symm)
              (fun u v hadj ↦ ?_) hdisj_nb.symm h2 h1))
            rcases hcov u v hadj with rfl | rfl | rfl | rfl <;> simp
        intro c₁ c₂ hc12 hno12 hcov' hdisj_c hd1 hd2
        rw [← card_neighborFinset_eq_degree] at hd1 hd2
        obtain ⟨a₁, b₁, hab1, hnb1⟩ := Finset.card_eq_two.mp hd1
        obtain ⟨y₂, hnb2⟩ := Finset.card_eq_one.mp hd2
        have ha1_adj : F.Adj c₁ a₁ :=
          (mem_neighborFinset _ _ _).mp (hnb1 ▸ Finset.mem_insert_self _ _)
        have hb1_adj : F.Adj c₁ b₁ :=
          (mem_neighborFinset _ _ _).mp
            (hnb1 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hy2_adj : F.Adj c₂ y₂ :=
          (mem_neighborFinset _ _ _).mp (hnb2 ▸ Finset.mem_singleton_self _)
        have ha1_c1 : a₁ ≠ c₁ := fun h ↦ F.loopless.irrefl _ (h ▸ ha1_adj)
        have hb1_c1 : b₁ ≠ c₁ := fun h ↦ F.loopless.irrefl _ (h ▸ hb1_adj)
        have hy2_c2 : y₂ ≠ c₂ := fun h ↦ F.loopless.irrefl _ (h ▸ hy2_adj)
        have ha1_c2 : a₁ ≠ c₂ := fun h ↦ hno12 (h ▸ ha1_adj)
        have hb1_c2 : b₁ ≠ c₂ := fun h ↦ hno12 (h ▸ hb1_adj)
        have hy2_c1 : y₂ ≠ c₁ := fun h ↦ hno12 (h ▸ hy2_adj.symm)
        have ha1_y2 : a₁ ≠ y₂ := fun h ↦ Finset.disjoint_left.mp hdisj_c
          (hnb1 ▸ Finset.mem_insert_self _ _) (h ▸ hnb2 ▸ Finset.mem_singleton_self _)
        have hb1_y2 : b₁ ≠ y₂ := fun h ↦ Finset.disjoint_left.mp hdisj_c
          (hnb1 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          (h ▸ hnb2 ▸ Finset.mem_singleton_self _)
        have hno_e : ∀ u v : W, u ≠ c₁ → u ≠ c₂ → v ≠ c₁ → v ≠ c₂ → ¬ F.Adj u v := by
          intro u v h1 h2 h3 h4 hadj
          rcases hcov' u v hadj with rfl | rfl | rfl | rfl
          exacts [h1 rfl, h2 rfl, h3 rfl, h4 rfl]
        have ha1_nc2 : ¬ F.Adj a₁ c₂ := fun h ↦ Finset.disjoint_left.mp hdisj_c
          ((mem_neighborFinset _ _ _).mpr ha1_adj) ((mem_neighborFinset _ _ _).mpr h.symm)
        have hb1_nc2 : ¬ F.Adj b₁ c₂ := fun h ↦ Finset.disjoint_left.mp hdisj_c
          ((mem_neighborFinset _ _ _).mpr hb1_adj) ((mem_neighborFinset _ _ _).mpr h.symm)
        have hall5 : ∀ w : W, w = a₁ ∨ w = c₁ ∨ w = b₁ ∨ w = c₂ ∨ w = y₂ := by
          intro w; obtain ⟨z, hz⟩ := has_neighbor_of_degree_pos h_iso w
          rcases hcov' w z hz with h | h | h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · rw [h] at hz
            have hm : w ∈ F.neighborFinset c₁ := (mem_neighborFinset _ _ _).mpr hz.symm
            rw [hnb1, Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl
            exacts [Or.inl rfl, Or.inr (Or.inr (Or.inl rfl))]
          · rw [h] at hz
            have hm : w ∈ F.neighborFinset c₂ := (mem_neighborFinset _ _ _).mpr hz.symm
            rw [hnb2, Finset.mem_singleton] at hm
            exact Or.inr (Or.inr (Or.inr (Or.inr hm)))
        have hy2_nc1 : ¬ F.Adj c₁ y₂ := fun h ↦ Finset.disjoint_left.mp hdisj_c
          ((mem_neighborFinset _ _ _).mpr h) ((mem_neighborFinset _ _ _).mpr hy2_adj)
        exact ⟨iso_path3_sum_path2 ha1_adj hb1_adj hy2_adj
          (hno_e a₁ b₁ ha1_c1 ha1_c2 hb1_c1 hb1_c2) hno12 hy2_nc1
          ha1_nc2 hb1_nc2
          (hno_e a₁ y₂ ha1_c1 ha1_c2 hy2_c1 hy2_c2)
          (hno_e b₁ y₂ hb1_c1 hb1_c2 hy2_c1 hy2_c2)
          ha1_c1 hb1_c1 hab1 ha1_c2 hb1_c2 ha1_y2 hb1_y2 hc12 hy2_c1 hy2_c2 hall5⟩
    · exfalso
      have hd1 : F.degree w₁ = 2 := by have := hdegF w₁; have := hdegF w₂; omega
      have hd2 : F.degree w₂ = 2 := by have := hdegF w₁; have := hdegF w₂; omega
      have hno12 : ¬ F.Adj w₁ w₂ := fun hadj12 ↦ by have := hadj_sum_le hadj12; omega
      rw [← card_neighborFinset_eq_degree] at hd1 hd2
      obtain ⟨a₁, b₁, hab1, hnb1⟩ := Finset.card_eq_two.mp hd1
      obtain ⟨a₂, b₂, hab2, hnb2⟩ := Finset.card_eq_two.mp hd2
      have ha1_adj : F.Adj w₁ a₁ :=
        (mem_neighborFinset _ _ _).mp (hnb1 ▸ Finset.mem_insert_self _ _)
      have hb1_adj : F.Adj w₁ b₁ :=
        (mem_neighborFinset _ _ _).mp
          (hnb1 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have ha2_adj : F.Adj w₂ a₂ :=
        (mem_neighborFinset _ _ _).mp (hnb2 ▸ Finset.mem_insert_self _ _)
      have hb2_adj : F.Adj w₂ b₂ :=
        (mem_neighborFinset _ _ _).mp
          (hnb2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have ha1_ne_a2 : a₁ ≠ a₂ := fun h ↦ Finset.disjoint_left.mp hdisj_nb
        (hnb1 ▸ Finset.mem_insert_self _ _) (h ▸ hnb2 ▸ Finset.mem_insert_self _ _)
      have ha1_ne_b2 : a₁ ≠ b₂ := fun h ↦ Finset.disjoint_left.mp hdisj_nb
        (hnb1 ▸ Finset.mem_insert_self _ _)
        (h ▸ hnb2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hb1_ne_a2 : b₁ ≠ a₂ := fun h ↦ Finset.disjoint_left.mp hdisj_nb
        (hnb1 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        (h ▸ hnb2 ▸ Finset.mem_insert_self _ _)
      have hb1_ne_b2 : b₁ ≠ b₂ := fun h ↦ Finset.disjoint_left.mp hdisj_nb
        (hnb1 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        (h ▸ hnb2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      obtain ⟨fS⟩ := hS
      have hhub_in1 := spiderSpanning_path3_contains_hub hn1
        (fS.toHom.map_adj ha1_adj.symm) (fS.toHom.map_adj hb1_adj)
        (fun h ↦ hab1 (fS.injective h))
      have hhub_in2 := spiderSpanning_path3_contains_hub hn1
        (fS.toHom.map_adj ha2_adj.symm) (fS.toHom.map_adj hb2_adj)
        (fun h ↦ hab2 (fS.injective h))
      have ha1_w2 : a₁ ≠ w₂ := fun h ↦ hno12 (h ▸ ha1_adj)
      have hb1_w2 : b₁ ≠ w₂ := fun h ↦ hno12 (h ▸ hb1_adj)
      have ha2_w1 : a₂ ≠ w₁ := fun h ↦ hno12 (h ▸ ha2_adj.symm)
      have hb2_w1 : b₂ ≠ w₁ := fun h ↦ hno12 (h ▸ hb2_adj.symm)
      rcases hhub_in1 with h1 | h1 | h1 <;> rcases hhub_in2 with h2 | h2 | h2 <;>
        have heq := fS.injective (h1.trans h2.symm) <;>
        first | exact ha1_ne_a2 heq | exact ha1_w2 heq | exact ha1_ne_b2 heq |
          exact ha2_w1 heq.symm | exact hw12 heq | exact hb2_w1 heq.symm |
          exact hb1_ne_a2 heq | exact hb1_w2 heq | exact hb1_ne_b2 heq

/-- **Proposition 1**: For every `n ≥ 3`, there exists a connected spanning
`F`-free subgraph of `completeBipartiteGraph (Fin n) (Fin n)` if and only if
`F ∉ {K₂, 2K₂, P₃, P₃ ∪ K₂, P₄}` (for `F` without isolated vertices). -/
theorem exists_connected_spanning_free_iff {W : Type*} [Fintype W]
    (F : SimpleGraph W) [DecidableRel F.Adj] (h_iso : ∀ w : W, 0 < F.degree w)
    {n : ℕ} (hn : 3 ≤ n) :
    (∃ G : SimpleGraph (Fin n ⊕ Fin n),
      G ≤ completeBipartiteGraph (Fin n) (Fin n) ∧ G.Connected ∧ F.Free G) ↔
      ¬ IsExcludedConnectedBipartite F := by
  classical
  refine ⟨fun ⟨G, h_le, h_conn, h_free⟩ hexcl ↦ ?_, fun hnot ↦ ?_⟩
  · exact h_free (isContained_of_isExcludedConnectedBipartite h_iso hexcl hn h_le h_conn)
  · by_cases hC : F.Free (circulantBipartiteGraph n 2)
    · exact ⟨circulantBipartiteGraph n 2, circulantBipartiteGraph_le n 2,
        connected_circulantBipartiteGraph (by omega) (by omega), hC⟩
    · by_cases hD : F.Free (doubleStarSpanning n)
      · exact ⟨doubleStarSpanning n, doubleStarSpanning_le n,
          connected_doubleStarSpanning (by omega), hD⟩
      · by_cases hS : F.Free (spiderSpanning n)
        · exact ⟨spiderSpanning n, spiderSpanning_le n,
            connected_spiderSpanning (by omega), hS⟩
        · simp only [SimpleGraph.Free, not_not] at hC hD hS
          exact absurd (isExcludedConnectedBipartite_of_three_witnesses h_iso hn hC hD hS) hnot

end Papers.arxiv_2502_09052
