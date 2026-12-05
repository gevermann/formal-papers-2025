module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janko Gravner, Alexander Holroyd, Sangchul
   Lee, David Sivakoff, "Polluted Modified Bootstrap Percolation", arXiv:2503.15746,
   https://arxiv.org/abs/2503.15746, DOI: https://doi.org/10.1214/25-ecp713. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.Polyomino
public import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Polluted Modified Bootstrap Percolation: Deterministic Dynamics and Lattice Geometry

This module defines the three-state polluted site space (`SiteState`) on $\mathbb{Z}^2$, discrete
axis-aligned rectangles (`rectFinset`), $\ell^\infty$ and $\ell^1$ lattice distances, the modified
bootstrap percolation update (`mbpStep`), its iterates (`mbpIter`), eventual occupation
(`EventuallyOccupied`), and the final configuration (`mbpFinal`), together with monotonicity,
least-fixed-point closure, finite stabilization, $\ell^1$-ball locality, block-$\sigma$-algebra
measurability, and dihedral $D_4$ + translation symmetries.
-/

public section

namespace Papers.arxiv_2503_15746

open MeasureTheory Combinatorics.Grid

/-! ### Three-state site space -/

/-- The three states of a site in $\mathbb{Z}^2$ (`main.tex:189-191`): `closed` (immune),
`openSite` (susceptible), or `occupied` (infected), ordered by infection monotonicity
`closed < openSite < occupied`. -/
inductive SiteState : Type
  | closed : SiteState
  | openSite : SiteState
  | occupied : SiteState
  deriving DecidableEq, Repr

/-- Canonical index `0, 1, 2` inducing the linear order `closed < openSite < occupied`. -/
def SiteState.toNat : SiteState → ℕ
  | .closed => 0
  | .openSite => 1
  | .occupied => 2

@[simp] lemma SiteState.toNat_closed : SiteState.closed.toNat = 0 := by rfl
@[simp] lemma SiteState.toNat_openSite : SiteState.openSite.toNat = 1 := by rfl
@[simp] lemma SiteState.toNat_occupied : SiteState.occupied.toNat = 2 := by rfl

lemma SiteState.toNat_injective : Function.Injective SiteState.toNat := by
  intro a b h; cases a <;> cases b <;> simp at h <;> rfl

/-- Finite enumeration of `SiteState`. -/
instance instFintypeSiteState : Fintype SiteState where
  elems := {.closed, .openSite, .occupied}
  complete := fun x ↦ by cases x <;> simp

/-- Linear order `closed < openSite < occupied` on `SiteState`. -/
instance instLinearOrderSiteState : LinearOrder SiteState :=
  LinearOrder.lift' SiteState.toNat SiteState.toNat_injective

lemma SiteState.le_iff_toNat_le {a b : SiteState} : a ≤ b ↔ a.toNat ≤ b.toNat := by rfl
lemma SiteState.lt_iff_toNat_lt {a b : SiteState} : a < b ↔ a.toNat < b.toNat := by rfl

@[simp] lemma SiteState.closed_le (a : SiteState) : .closed ≤ a := by
  rw [SiteState.le_iff_toNat_le]; cases a <;> simp

@[simp] lemma SiteState.le_occupied (a : SiteState) : a ≤ .occupied := by
  rw [SiteState.le_iff_toNat_le]; cases a <;> simp

@[simp] lemma SiteState.le_closed_iff {a : SiteState} : a ≤ .closed ↔ a = .closed := by
  rw [SiteState.le_iff_toNat_le]; cases a <;> simp

@[simp] lemma SiteState.occupied_le_iff {a : SiteState} : .occupied ≤ a ↔ a = .occupied := by
  rw [SiteState.le_iff_toNat_le]; cases a <;> simp

lemma SiteState.openSite_le_occupied : SiteState.openSite ≤ .occupied := by
  rw [SiteState.le_iff_toNat_le]; simp

/-- Discrete measurable space on `SiteState`. -/
instance instMeasurableSpaceSiteState : MeasurableSpace SiteState := ⊤

/-- Singleton measurability on `SiteState`. -/
instance instMeasurableSingletonClassSiteState : MeasurableSingletonClass SiteState :=
  ⟨fun _ ↦ trivial⟩

/-! ### Lattice geometry on $\mathbb{Z}^2$ -/

/-- Axis-aligned discrete rectangle $[x_0, x_0 + W - 1] \times [y_0, y_0 + H - 1] \subset
\mathbb{Z}^2$. -/
def rectFinset (x₀ y₀ : ℤ) (W H : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Ico x₀ (x₀ + (W : ℤ)) ×ˢ Finset.Ico y₀ (y₀ + (H : ℤ))

lemma rectFinset_def (x₀ y₀ : ℤ) (W H : ℕ) :
    rectFinset x₀ y₀ W H = Finset.Ico x₀ (x₀ + (W : ℤ)) ×ˢ Finset.Ico y₀ (y₀ + (H : ℤ)) := by rfl

@[simp] lemma mem_rectFinset_iff {x₀ y₀ : ℤ} {W H : ℕ} {z : ℤ × ℤ} :
    z ∈ rectFinset x₀ y₀ W H ↔
      (x₀ ≤ z.1 ∧ z.1 < x₀ + (W : ℤ)) ∧ (y₀ ≤ z.2 ∧ z.2 < y₀ + (H : ℤ)) := by
  simp [rectFinset]

@[simp] lemma card_rectFinset (x₀ y₀ : ℤ) (W H : ℕ) :
    (rectFinset x₀ y₀ W H).card = W * H := by
  simp [rectFinset]

@[simp] lemma rectFinset_nonempty_iff {x₀ y₀ : ℤ} {W H : ℕ} :
    (rectFinset x₀ y₀ W H).Nonempty ↔ 1 ≤ W ∧ 1 ≤ H := by
  simp [rectFinset, Finset.nonempty_Ico]; omega

/-- Planar $\ell^\infty$ distance $\max(|u_1 - v_1|, |u_2 - v_2|)$ on $\mathbb{Z}^2$. -/
def lInfDistZ2 (u v : ℤ × ℤ) : ℕ :=
  max (u.1 - v.1).natAbs (u.2 - v.2).natAbs

lemma lInfDistZ2_def (u v : ℤ × ℤ) :
    lInfDistZ2 u v = max (u.1 - v.1).natAbs (u.2 - v.2).natAbs := by rfl

@[simp] lemma lInfDistZ2_self (u : ℤ × ℤ) : lInfDistZ2 u u = 0 := by simp [lInfDistZ2]

lemma lInfDistZ2_comm (u v : ℤ × ℤ) : lInfDistZ2 u v = lInfDistZ2 v u := by
  unfold lInfDistZ2; omega

lemma lInfDistZ2_triangle (u v w : ℤ × ℤ) :
    lInfDistZ2 u w ≤ lInfDistZ2 u v + lInfDistZ2 v w := by
  unfold lInfDistZ2; omega

lemma lInfDistZ2_le_iff {u v : ℤ × ℤ} {r : ℕ} :
    lInfDistZ2 u v ≤ r ↔ (u.1 - v.1).natAbs ≤ r ∧ (u.2 - v.2).natAbs ≤ r :=
  max_le_iff

lemma lInfDistZ2_le_one_of_adj {u v : ℤ × ℤ} (h : gridGraphZ2.Adj u v) :
    lInfDistZ2 u v ≤ 1 := by
  rw [gridGraphZ2_adj] at h; rw [lInfDistZ2_le_iff]; omega

/-- Planar $\ell^1$ distance $|u_1 - v_1| + |u_2 - v_2|$ on $\mathbb{Z}^2$. -/
def l1DistZ2 (u v : ℤ × ℤ) : ℕ :=
  (u.1 - v.1).natAbs + (u.2 - v.2).natAbs

lemma l1DistZ2_def (u v : ℤ × ℤ) :
    l1DistZ2 u v = (u.1 - v.1).natAbs + (u.2 - v.2).natAbs := by rfl

@[simp] lemma l1DistZ2_self (u : ℤ × ℤ) : l1DistZ2 u u = 0 := by simp [l1DistZ2]

lemma l1DistZ2_comm (u v : ℤ × ℤ) : l1DistZ2 u v = l1DistZ2 v u := by
  unfold l1DistZ2; omega

lemma l1DistZ2_triangle (u v w : ℤ × ℤ) :
    l1DistZ2 u w ≤ l1DistZ2 u v + l1DistZ2 v w := by
  unfold l1DistZ2; omega

/-- Finite $\ell^1$ ball of radius $r$ around $x \in \mathbb{Z}^2$. -/
def l1BallFinset (x : ℤ × ℤ) (r : ℕ) : Finset (ℤ × ℤ) :=
  (rectFinset (x.1 - r) (x.2 - r) (2 * r + 1) (2 * r + 1)).filter fun y ↦ l1DistZ2 y x ≤ r

@[simp] lemma mem_l1BallFinset_iff {x y : ℤ × ℤ} {r : ℕ} :
    y ∈ l1BallFinset x r ↔ l1DistZ2 y x ≤ r := by
  unfold l1BallFinset
  rw [Finset.mem_filter, mem_rectFinset_iff, l1DistZ2_def]
  omega

/-! ### Modified bootstrap percolation dynamics -/

/-- Whether site $x$ has an occupied East or West nearest neighbor (`main.tex:197`). -/
def hasHorizOccupied (ξ : (ℤ × ℤ) → SiteState) (x : ℤ × ℤ) : Prop :=
  ξ (x.1 - 1, x.2) = .occupied ∨ ξ (x.1 + 1, x.2) = .occupied

/-- Whether site $x$ has an occupied North or South nearest neighbor (`main.tex:197`). -/
def hasVertOccupied (ξ : (ℤ × ℤ) → SiteState) (x : ℤ × ℤ) : Prop :=
  ξ (x.1, x.2 - 1) = .occupied ∨ ξ (x.1, x.2 + 1) = .occupied

/-- Whether site $x$ has both North and South nearest neighbors occupied (`main.tex:516-518`). -/
def hasBothVertOccupied (ξ : (ℤ × ℤ) → SiteState) (x : ℤ × ℤ) : Prop :=
  ξ (x.1, x.2 - 1) = .occupied ∧ ξ (x.1, x.2 + 1) = .occupied

@[simp] lemma hasHorizOccupied_iff {ξ : (ℤ × ℤ) → SiteState} {x : ℤ × ℤ} :
    hasHorizOccupied ξ x ↔ ξ (x.1 - 1, x.2) = .occupied ∨ ξ (x.1 + 1, x.2) = .occupied := by rfl

@[simp] lemma hasVertOccupied_iff {ξ : (ℤ × ℤ) → SiteState} {x : ℤ × ℤ} :
    hasVertOccupied ξ x ↔ ξ (x.1, x.2 - 1) = .occupied ∨ ξ (x.1, x.2 + 1) = .occupied := by rfl

@[simp] lemma hasBothVertOccupied_iff {ξ : (ℤ × ℤ) → SiteState} {x : ℤ × ℤ} :
    hasBothVertOccupied ξ x ↔ ξ (x.1, x.2 - 1) = .occupied ∧ ξ (x.1, x.2 + 1) = .occupied := by
  rfl

instance instDecidableHasHorizOccupied (ξ : (ℤ × ℤ) → SiteState) (x : ℤ × ℤ) :
    Decidable (hasHorizOccupied ξ x) :=
  decidable_of_iff' _ hasHorizOccupied_iff

instance instDecidableHasVertOccupied (ξ : (ℤ × ℤ) → SiteState) (x : ℤ × ℤ) :
    Decidable (hasVertOccupied ξ x) :=
  decidable_of_iff' _ hasVertOccupied_iff

instance instDecidableHasBothVertOccupied (ξ : (ℤ × ℤ) → SiteState) (x : ℤ × ℤ) :
    Decidable (hasBothVertOccupied ξ x) :=
  decidable_of_iff' _ hasBothVertOccupied_iff

/-- One deterministic step of polluted modified bootstrap percolation (`main.tex:195-198`). -/
def mbpStep (ξ : (ℤ × ℤ) → SiteState) (x : ℤ × ℤ) : SiteState :=
  match ξ x with
  | .closed => .closed
  | .occupied => .occupied
  | .openSite => if hasHorizOccupied ξ x ∧ hasVertOccupied ξ x then .occupied else .openSite

lemma mbpStep_def (ξ : (ℤ × ℤ) → SiteState) (x : ℤ × ℤ) :
    mbpStep ξ x = match ξ x with
      | .closed => .closed
      | .occupied => .occupied
      | .openSite => if hasHorizOccupied ξ x ∧ hasVertOccupied ξ x then .occupied else .openSite :=
  by rfl

@[simp] lemma mbpStep_of_closed {ξ : (ℤ × ℤ) → SiteState} {x : ℤ × ℤ} (h : ξ x = .closed) :
    mbpStep ξ x = .closed := by simp [mbpStep, h]

@[simp] lemma mbpStep_of_occupied {ξ : (ℤ × ℤ) → SiteState} {x : ℤ × ℤ} (h : ξ x = .occupied) :
    mbpStep ξ x = .occupied := by simp [mbpStep, h]

lemma mbpStep_of_openSite {ξ : (ℤ × ℤ) → SiteState} {x : ℤ × ℤ} (h : ξ x = .openSite) :
    mbpStep ξ x = if hasHorizOccupied ξ x ∧ hasVertOccupied ξ x then .occupied else .openSite := by
  simp [mbpStep, h]

@[simp] lemma mbpStep_eq_closed_iff {ξ : (ℤ × ℤ) → SiteState} {x : ℤ × ℤ} :
    mbpStep ξ x = .closed ↔ ξ x = .closed := by
  unfold mbpStep
  rcases ξ x with _ | _ | _ <;> split_ifs <;> simp

lemma mbpStep_eq_occupied_iff {ξ : (ℤ × ℤ) → SiteState} {x : ℤ × ℤ} :
    mbpStep ξ x = .occupied ↔
      ξ x = .occupied ∨ (ξ x ≠ .closed ∧ hasHorizOccupied ξ x ∧ hasVertOccupied ξ x) := by
  rcases h : ξ x with _ | _ | _
  · rw [mbpStep_of_closed h]; simp
  · rw [mbpStep_of_openSite h]
    split_ifs with g
    · exact iff_of_true rfl (Or.inr ⟨by decide, g⟩)
    · exact iff_of_false (by decide) fun H ↦ H.elim (by decide) fun ⟨_, hg⟩ ↦ g hg
  · rw [mbpStep_of_occupied h]; simp

/-- $n$-step iterate of `mbpStep`. -/
def mbpIter (n : ℕ) (ξ : (ℤ × ℤ) → SiteState) : (ℤ × ℤ) → SiteState :=
  mbpStep^[n] ξ

@[simp] lemma mbpIter_zero (ξ : (ℤ × ℤ) → SiteState) : mbpIter 0 ξ = ξ := by rfl

@[simp] lemma mbpIter_succ (n : ℕ) (ξ : (ℤ × ℤ) → SiteState) :
    mbpIter (n + 1) ξ = mbpStep (mbpIter n ξ) := by
  simp [mbpIter, Function.iterate_succ_apply']

lemma mbpIter_add (m n : ℕ) (ξ : (ℤ × ℤ) → SiteState) :
    mbpIter (m + n) ξ = mbpIter m (mbpIter n ξ) :=
  Function.iterate_add_apply mbpStep m n ξ

@[simp] lemma mbpIter_eq_closed_iff {n : ℕ} {ξ : (ℤ × ℤ) → SiteState} {x : ℤ × ℤ} :
    mbpIter n ξ x = .closed ↔ ξ x = .closed := by
  induction n with
  | zero => simp
  | succ n ih => rw [mbpIter_succ, mbpStep_eq_closed_iff, ih]

/-- Site $x$ is eventually occupied from initial configuration $\xi$. -/
def EventuallyOccupied (ξ : (ℤ × ℤ) → SiteState) (x : ℤ × ℤ) : Prop :=
  ∃ n : ℕ, mbpIter n ξ x = .occupied

lemma eventuallyOccupied_iff {ξ : (ℤ × ℤ) → SiteState} {x : ℤ × ℤ} :
    EventuallyOccupied ξ x ↔ ∃ n : ℕ, mbpIter n ξ x = .occupied := by rfl

lemma EventuallyOccupied.of_occupied {ξ : (ℤ × ℤ) → SiteState} {x : ℤ × ℤ}
    (h : ξ x = .occupied) : EventuallyOccupied ξ x :=
  ⟨0, by simpa using h⟩

lemma EventuallyOccupied.ne_closed {ξ : (ℤ × ℤ) → SiteState} {x : ℤ × ℤ}
    (h : EventuallyOccupied ξ x) : ξ x ≠ .closed := by
  rcases h with ⟨n, hn⟩
  intro hc
  rw [← mbpIter_eq_closed_iff (n := n)] at hc
  rw [hc] at hn
  exact absurd hn (by decide)

/-- Final limiting configuration of modified bootstrap percolation (`main.tex:498`, `531`). -/
noncomputable def mbpFinal (ξ : (ℤ × ℤ) → SiteState) (x : ℤ × ℤ) : SiteState := by
  classical
  exact if ξ x = .closed then .closed
    else if EventuallyOccupied ξ x then .occupied
    else .openSite

@[simp] lemma mbpFinal_eq_closed_iff {ξ : (ℤ × ℤ) → SiteState} {x : ℤ × ℤ} :
    mbpFinal ξ x = .closed ↔ ξ x = .closed := by
  classical
  by_cases hc : ξ x = .closed
  · simp [mbpFinal, hc]
  · by_cases ho : EventuallyOccupied ξ x <;> simp [mbpFinal, hc, ho]

@[simp] lemma mbpFinal_eq_occupied_iff {ξ : (ℤ × ℤ) → SiteState} {x : ℤ × ℤ} :
    mbpFinal ξ x = .occupied ↔ EventuallyOccupied ξ x := by
  classical
  constructor
  · intro h
    by_cases hc : ξ x = .closed
    · simp [mbpFinal, hc] at h
    · by_cases ho : EventuallyOccupied ξ x
      · exact ho
      · simp [mbpFinal, hc, ho] at h
  · intro ho
    have hc : ξ x ≠ .closed := ho.ne_closed
    simp [mbpFinal, hc, ho]

lemma mbpFinal_eq_openSite_iff {ξ : (ℤ × ℤ) → SiteState} {x : ℤ × ℤ} :
    mbpFinal ξ x = .openSite ↔ ξ x ≠ .closed ∧ ¬ EventuallyOccupied ξ x := by
  classical
  by_cases hc : ξ x = .closed
  · simp [mbpFinal, hc]
  · by_cases ho : EventuallyOccupied ξ x <;> simp [mbpFinal, hc, ho]

/-! ### Monotonicity, least-fixed-point closure, stabilization, and locality -/

lemma le_mbpStep (ξ : (ℤ × ℤ) → SiteState) : ξ ≤ mbpStep ξ := by
  intro x
  unfold mbpStep
  rcases ξ x with _ | _ | _
  · exact le_rfl
  · split_ifs <;> simp
  · exact le_rfl

lemma mbpIter_mono_nat (ξ : (ℤ × ℤ) → SiteState) : Monotone fun n ↦ mbpIter n ξ :=
  monotone_nat_of_le_succ fun n ↦ by rw [mbpIter_succ]; exact le_mbpStep _

lemma mbpIter_eq_occupied_of_le {m n : ℕ} (hmn : m ≤ n) {ξ : (ℤ × ℤ) → SiteState} {x : ℤ × ℤ}
    (hm : mbpIter m ξ x = .occupied) : mbpIter n ξ x = .occupied := by
  have hle : mbpIter m ξ x ≤ mbpIter n ξ x := mbpIter_mono_nat ξ hmn x
  rw [hm, SiteState.occupied_le_iff] at hle
  exact hle

lemma mbpStep_mono : Monotone mbpStep := by
  intro ξ₁ ξ₂ hle x
  have hx : ξ₁ x ≤ ξ₂ x := hle x
  rcases h1 : ξ₁ x with _ | _ | _
  · rw [mbpStep_of_closed h1]; exact SiteState.closed_le _
  · rcases h2 : ξ₂ x with _ | _ | _
    · exfalso; rw [h1, h2, SiteState.le_iff_toNat_le] at hx; simp at hx
    · rw [mbpStep_of_openSite h1, mbpStep_of_openSite h2]
      split_ifs with g1 g2 g2
      · exact le_rfl
      · exfalso; apply g2
        refine ⟨?_, ?_⟩
        · exact g1.1.elim (fun h ↦ Or.inl (SiteState.occupied_le_iff.mp (h ▸ hle _)))
            (fun h ↦ Or.inr (SiteState.occupied_le_iff.mp (h ▸ hle _)))
        · exact g1.2.elim (fun h ↦ Or.inl (SiteState.occupied_le_iff.mp (h ▸ hle _)))
            (fun h ↦ Or.inr (SiteState.occupied_le_iff.mp (h ▸ hle _)))
      · exact SiteState.openSite_le_occupied
      · exact le_rfl
    · rw [mbpStep_of_occupied h2]; exact SiteState.le_occupied _
  · have h2 : ξ₂ x = .occupied := SiteState.occupied_le_iff.mp (h1 ▸ hx)
    rw [mbpStep_of_occupied h1, mbpStep_of_occupied h2]

lemma mbpIter_mono (n : ℕ) : Monotone (mbpIter n) :=
  mbpStep_mono.iterate n

lemma EventuallyOccupied.mono {ξ₁ ξ₂ : (ℤ × ℤ) → SiteState} (hle : ξ₁ ≤ ξ₂) {x : ℤ × ℤ}
    (h : EventuallyOccupied ξ₁ x) : EventuallyOccupied ξ₂ x := by
  rcases h with ⟨n, hn⟩
  exact ⟨n, SiteState.occupied_le_iff.mp (hn ▸ mbpIter_mono n hle x)⟩

lemma mbpFinal_mono : Monotone mbpFinal := by
  classical
  intro ξ₁ ξ₂ hle x
  have hx := hle x
  rcases h1 : mbpFinal ξ₁ x with _ | _ | _
  · exact SiteState.closed_le _
  · rw [mbpFinal_eq_openSite_iff] at h1
    have hc2 : ξ₂ x ≠ .closed := by
      intro hc2; rw [hc2, SiteState.le_closed_iff] at hx; exact h1.1 hx
    by_cases ho2 : EventuallyOccupied ξ₂ x <;> simp [mbpFinal, hc2, ho2]
  · rw [mbpFinal_eq_occupied_iff] at h1
    rw [mbpFinal_eq_occupied_iff.mpr (h1.mono hle)]

lemma le_mbpFinal (ξ : (ℤ × ℤ) → SiteState) : ξ ≤ mbpFinal ξ := by
  intro x
  rcases h : ξ x with _ | _ | _
  · rw [mbpFinal_eq_closed_iff.mpr h]
  · have hc : ξ x ≠ .closed := by rw [h]; decide
    by_cases ho : EventuallyOccupied ξ x
    · rw [mbpFinal_eq_occupied_iff.mpr ho]; simp
    · rw [mbpFinal_eq_openSite_iff.mpr ⟨hc, ho⟩]
  · rw [mbpFinal_eq_occupied_iff.mpr (EventuallyOccupied.of_occupied h)]

lemma mbpIter_le_mbpFinal (n : ℕ) (ξ : (ℤ × ℤ) → SiteState) : mbpIter n ξ ≤ mbpFinal ξ := by
  intro x
  rcases h : mbpIter n ξ x with _ | _ | _
  · exact SiteState.closed_le _
  · have hc : ξ x ≠ .closed := by
      intro hc
      rw [← mbpIter_eq_closed_iff (n := n)] at hc
      rw [hc] at h
      exact absurd h (by decide)
    by_cases ho : EventuallyOccupied ξ x
    · rw [mbpFinal_eq_occupied_iff.mpr ho]; simp
    · rw [mbpFinal_eq_openSite_iff.mpr ⟨hc, ho⟩]
  · rw [mbpFinal_eq_occupied_iff.mpr ⟨n, h⟩]

/-- Infection rule on `EventuallyOccupied`: if $x$ is not initially closed and eventually acquires
an occupied horizontal neighbor and an occupied vertical neighbor, then $x$ is eventually occupied.
-/
lemma EventuallyOccupied.of_neighbors {ξ : (ℤ × ℤ) → SiteState} {x : ℤ × ℤ} (hc : ξ x ≠ .closed)
    (hH : EventuallyOccupied ξ (x.1 - 1, x.2) ∨ EventuallyOccupied ξ (x.1 + 1, x.2))
    (hV : EventuallyOccupied ξ (x.1, x.2 - 1) ∨ EventuallyOccupied ξ (x.1, x.2 + 1)) :
    EventuallyOccupied ξ x := by
  obtain ⟨n₁, hn₁⟩ : ∃ n₁, hasHorizOccupied (mbpIter n₁ ξ) x := by
    rcases hH with ⟨n, hn⟩ | ⟨n, hn⟩
    · exact ⟨n, Or.inl hn⟩
    · exact ⟨n, Or.inr hn⟩
  obtain ⟨n₂, hn₂⟩ : ∃ n₂, hasVertOccupied (mbpIter n₂ ξ) x := by
    rcases hV with ⟨n, hn⟩ | ⟨n, hn⟩
    · exact ⟨n, Or.inl hn⟩
    · exact ⟨n, Or.inr hn⟩
  refine ⟨max n₁ n₂ + 1, ?_⟩
  rw [mbpIter_succ, mbpStep_eq_occupied_iff]
  right
  refine ⟨fun h ↦ hc (mbpIter_eq_closed_iff.mp h), ?_, ?_⟩
  · rcases hn₁ with h | h
    · left; exact mbpIter_eq_occupied_of_le (le_max_left n₁ n₂) h
    · right; exact mbpIter_eq_occupied_of_le (le_max_left n₁ n₂) h
  · rcases hn₂ with h | h
    · left; exact mbpIter_eq_occupied_of_le (le_max_right n₁ n₂) h
    · right; exact mbpIter_eq_occupied_of_le (le_max_right n₁ n₂) h

/-- `mbpFinal ξ` is a fixed point of `mbpStep`. -/
@[simp] lemma mbpStep_mbpFinal (ξ : (ℤ × ℤ) → SiteState) : mbpStep (mbpFinal ξ) = mbpFinal ξ := by
  ext x
  rcases h : mbpFinal ξ x with _ | _ | _
  · exact mbpStep_of_closed h
  · rw [mbpStep_of_openSite h]
    split_ifs with g
    · rw [mbpFinal_eq_openSite_iff] at h
      exfalso
      apply h.2
      refine EventuallyOccupied.of_neighbors h.1 ?_ ?_
      · rcases g.1 with hl | hr
        · left; exact mbpFinal_eq_occupied_iff.mp hl
        · right; exact mbpFinal_eq_occupied_iff.mp hr
      · rcases g.2 with hd | hu
        · left; exact mbpFinal_eq_occupied_iff.mp hd
        · right; exact mbpFinal_eq_occupied_iff.mp hu
    · rfl
  · exact mbpStep_of_occupied h

/-- Inductively closed superset principle: if $S \subseteq \mathbb{Z}^2$ contains all initially
occupied sites of $\xi$ and is closed under horizontal+vertical infection on non-closed sites, then
every eventually occupied site of $\xi$ belongs to $S$. -/
lemma eventuallyOccupied_subset_of_closed {ξ : (ℤ × ℤ) → SiteState} {S : Set (ℤ × ℤ)}
    (hinit : ∀ x, ξ x = .occupied → x ∈ S)
    (hstep : ∀ x, ξ x ≠ .closed →
      ((x.1 - 1, x.2) ∈ S ∨ (x.1 + 1, x.2) ∈ S) →
      ((x.1, x.2 - 1) ∈ S ∨ (x.1, x.2 + 1) ∈ S) → x ∈ S) :
    {x | EventuallyOccupied ξ x} ⊆ S := by
  have hiter : ∀ n x, mbpIter n ξ x = .occupied → x ∈ S := by
    intro n
    induction n with
    | zero => intro x hx; exact hinit x (by simpa using hx)
    | succ n ih =>
      intro x hx
      rw [mbpIter_succ, mbpStep_eq_occupied_iff] at hx
      rcases hx with hx | ⟨hc, hH, hV⟩
      · exact ih x hx
      · refine hstep x (fun h ↦ hc (mbpIter_eq_closed_iff.mpr h)) ?_ ?_
        · rcases hH with h | h
          · exact Or.inl (ih _ h)
          · exact Or.inr (ih _ h)
        · rcases hV with h | h
          · exact Or.inl (ih _ h)
          · exact Or.inr (ih _ h)
  rintro x ⟨n, hn⟩
  exact hiter n x hn

/-- Starting the dynamics from an intermediate iterate `mbpIter T ξ` yields the same final
configuration as starting from `ξ`. -/
@[simp] lemma mbpFinal_mbpIter (T : ℕ) (ξ : (ℤ × ℤ) → SiteState) :
    mbpFinal (mbpIter T ξ) = mbpFinal ξ := by
  ext x
  have hc : mbpIter T ξ x = .closed ↔ ξ x = .closed := mbpIter_eq_closed_iff
  have ho : EventuallyOccupied (mbpIter T ξ) x ↔ EventuallyOccupied ξ x := by
    constructor
    · rintro ⟨n, hn⟩; exact ⟨n + T, by rw [mbpIter_add]; exact hn⟩
    · rintro ⟨n, hn⟩
      by_cases hle : n ≤ T
      · exact ⟨0, by simpa using mbpIter_eq_occupied_of_le hle hn⟩
      · refine ⟨n - T, ?_⟩
        rw [← mbpIter_add, Nat.sub_add_cancel (by omega)]
        exact hn
  rcases h : mbpFinal ξ x with _ | _ | _
  · rw [mbpFinal_eq_closed_iff] at h ⊢; exact hc.mpr h
  · rw [mbpFinal_eq_openSite_iff] at h ⊢; exact ⟨hc.not.mpr h.1, ho.not.mpr h.2⟩
  · rw [mbpFinal_eq_occupied_iff] at h ⊢; exact ho.mpr h

/-- Every finite set $F \subset \mathbb{Z}^2$ stabilizes to `mbpFinal ξ` at some finite step $T$. -/
lemma exists_mbpIter_eq_mbpFinal_on_finset (ξ : (ℤ × ℤ) → SiteState) (F : Finset (ℤ × ℤ)) :
    ∃ T : ℕ, ∀ t ≥ T, ∀ x ∈ F, mbpIter t ξ x = mbpFinal ξ x := by
  classical
  let T := (F.attach.filter fun x ↦ EventuallyOccupied ξ x.1).sup fun x ↦
    if h : EventuallyOccupied ξ x.1 then Classical.choose h else 0
  refine ⟨T, fun t ht x hxF ↦ ?_⟩
  rcases hfin : mbpFinal ξ x with _ | _ | _
  · rw [mbpFinal_eq_closed_iff] at hfin
    exact mbpIter_eq_closed_iff.mpr hfin
  · rw [mbpFinal_eq_openSite_iff] at hfin
    rcases hiter : mbpIter t ξ x with _ | _ | _
    · exact absurd (mbpIter_eq_closed_iff.mp hiter) hfin.1
    · rfl
    · exact absurd ⟨t, hiter⟩ hfin.2
  · rw [mbpFinal_eq_occupied_iff] at hfin
    have hmem : ⟨x, hxF⟩ ∈ F.attach.filter (fun y ↦ EventuallyOccupied ξ y.1) := by
      simp [hfin]
    have hle : Classical.choose hfin ≤ T := by
      have := Finset.le_sup (f := fun y : {y // y ∈ F} ↦
        if h : EventuallyOccupied ξ y.1 then Classical.choose h else 0) hmem
      simpa [hfin] using this
    exact mbpIter_eq_occupied_of_le (hle.trans ht) (Classical.choose_spec hfin)

lemma mbpStep_congr {ξ₁ ξ₂ : (ℤ × ℤ) → SiteState} {x₁ x₂ : ℤ × ℤ} (hx : ξ₁ x₁ = ξ₂ x₂)
    (hHV : (hasHorizOccupied ξ₁ x₁ ∧ hasVertOccupied ξ₁ x₁) ↔
      (hasHorizOccupied ξ₂ x₂ ∧ hasVertOccupied ξ₂ x₂)) :
    mbpStep ξ₁ x₁ = mbpStep ξ₂ x₂ := by
  rcases h1 : ξ₁ x₁ with _ | _ | _
  · rw [mbpStep_of_closed h1, mbpStep_of_closed (hx.symm.trans h1)]
  · rw [mbpStep_of_openSite h1, mbpStep_of_openSite (hx.symm.trans h1)]
    simp only [hHV]
  · rw [mbpStep_of_occupied h1, mbpStep_of_occupied (hx.symm.trans h1)]

/-- Locality of `mbpIter`: the state of $x$ after $n$ steps depends only on the $\ell^1$-ball of
radius $n$ around $x$. -/
lemma mbpIter_congr_l1Ball {n : ℕ} {ξ₁ ξ₂ : (ℤ × ℤ) → SiteState} {x : ℤ × ℤ}
    (h : ∀ y, l1DistZ2 y x ≤ n → ξ₁ y = ξ₂ y) :
    mbpIter n ξ₁ x = mbpIter n ξ₂ x := by
  induction n generalizing x with
  | zero => simp [h x (by simp)]
  | succ n ih =>
    have hstep (w : ℤ × ℤ) (hw : l1DistZ2 w x ≤ 1) : mbpIter n ξ₁ w = mbpIter n ξ₂ w :=
      ih fun y hy ↦ h y ((l1DistZ2_triangle y w x).trans (by omega))
    have hx := hstep x (by simp)
    have hW := hstep (x.1 - 1, x.2) (by simp [l1DistZ2])
    have hE := hstep (x.1 + 1, x.2) (by simp [l1DistZ2])
    have hS := hstep (x.1, x.2 - 1) (by simp [l1DistZ2])
    have hN := hstep (x.1, x.2 + 1) (by simp [l1DistZ2])
    rw [mbpIter_succ, mbpIter_succ]
    exact mbpStep_congr hx (by simp [hW, hE, hS, hN])

/-- `mbpIter n · x` is measurable with respect to the finite coordinate block
`l1BallFinset x n`. -/
lemma measurable_blockSigma_mbpIter (n : ℕ) (x : ℤ × ℤ) :
    Measurable[TauCeti.Probability.blockSigma
      (fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i) (l1BallFinset x n : Set (ℤ × ℤ))]
      (fun ξ ↦ mbpIter n ξ x) := by
  classical
  let B := l1BallFinset x n
  let res : ((ℤ × ℤ) → SiteState) → (B → SiteState) := fun ξ y ↦ ξ y.1
  let extCfg : (B → SiteState) → ((ℤ × ℤ) → SiteState) :=
    fun σ y ↦ if hy : y ∈ B then σ ⟨y, hy⟩ else .openSite
  have hres : Measurable[TauCeti.Probability.blockSigma
      (fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i) (B : Set (ℤ × ℤ))] res :=
    @Measurable.of_eval _ _ _
      (TauCeti.Probability.blockSigma (fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i) (B : Set (ℤ × ℤ)))
      _ res fun (y : B) ↦
        TauCeti.Probability.measurable_blockSigma_of_mem
          (Z := fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i) y.2
  have heq : (fun ξ ↦ mbpIter n ξ x) = (fun σ ↦ mbpIter n (extCfg σ) x) ∘ res := by
    ext ξ
    exact mbpIter_congr_l1Ball fun y hy ↦ by
      have hyB : y ∈ B := mem_l1BallFinset_iff.mpr hy
      simp [res, extCfg, hyB]
  rw [heq]
  exact (measurable_of_countable _).comp hres

lemma measurable_mbpIter (n : ℕ) (x : ℤ × ℤ) :
    Measurable fun ξ : (ℤ × ℤ) → SiteState ↦ mbpIter n ξ x :=
  (measurable_blockSigma_mbpIter n x).mono
    (TauCeti.Probability.blockSigma_le _ fun i _ ↦ measurable_pi_apply i) le_rfl

lemma measurableSet_eventuallyOccupied (x : ℤ × ℤ) :
    MeasurableSet {ξ : (ℤ × ℤ) → SiteState | EventuallyOccupied ξ x} := by
  have : {ξ : (ℤ × ℤ) → SiteState | EventuallyOccupied ξ x} =
      ⋃ n : ℕ, (fun ξ ↦ mbpIter n ξ x) ⁻¹' {.occupied} := by
    ext ξ; simp [eventuallyOccupied_iff]
  rw [this]
  exact MeasurableSet.iUnion fun n ↦
    (measurableSet_singleton SiteState.occupied).preimage (measurable_mbpIter n x)

/-! ### Dihedral $D_4$ and translation symmetries of `mbpStep` -/

lemma mbpStep_comp_translate (v : ℤ × ℤ) (ξ : (ℤ × ℤ) → SiteState) :
    mbpStep (fun x ↦ ξ (x + v)) = fun x ↦ mbpStep ξ (x + v) := by
  ext x
  refine mbpStep_congr rfl ?_
  have hW : (x.1 - 1, x.2) + v = ((x + v).1 - 1, (x + v).2) := Prod.ext (by simp; omega) (by simp)
  have hE : (x.1 + 1, x.2) + v = ((x + v).1 + 1, (x + v).2) := Prod.ext (by simp; omega) (by simp)
  have hS : (x.1, x.2 - 1) + v = ((x + v).1, (x + v).2 - 1) := Prod.ext (by simp) (by simp; omega)
  have hN : (x.1, x.2 + 1) + v = ((x + v).1, (x + v).2 + 1) := Prod.ext (by simp) (by simp; omega)
  simp [hasHorizOccupied, hasVertOccupied, hW, hE, hS, hN]

lemma mbpStep_comp_swap (ξ : (ℤ × ℤ) → SiteState) :
    mbpStep (ξ ∘ Prod.swap) = mbpStep ξ ∘ Prod.swap := by
  ext ⟨x, y⟩
  exact mbpStep_congr rfl (by simp [hasHorizOccupied, hasVertOccupied, and_comm])

lemma mbpStep_comp_negFst (ξ : (ℤ × ℤ) → SiteState) :
    mbpStep (fun z ↦ ξ (-z.1, z.2)) = fun z ↦ mbpStep ξ (-z.1, z.2) := by
  ext ⟨x, y⟩
  have h1 : -(x - 1) = -x + 1 := by omega
  have h2 : -(x + 1) = -x - 1 := by omega
  exact mbpStep_congr rfl (by simp [hasHorizOccupied, hasVertOccupied, h1, h2, or_comm])

lemma mbpStep_comp_negSnd (ξ : (ℤ × ℤ) → SiteState) :
    mbpStep (fun z ↦ ξ (z.1, -z.2)) = fun z ↦ mbpStep ξ (z.1, -z.2) := by
  ext ⟨x, y⟩
  have h1 : -(y - 1) = -y + 1 := by omega
  have h2 : -(y + 1) = -y - 1 := by omega
  exact mbpStep_congr rfl (by simp [hasHorizOccupied, hasVertOccupied, h1, h2, or_comm])

lemma eventuallyOccupied_comp_translate {v : ℤ × ℤ} {ξ : (ℤ × ℤ) → SiteState} {x : ℤ × ℤ} :
    EventuallyOccupied (fun y ↦ ξ (y + v)) x ↔ EventuallyOccupied ξ (x + v) := by
  have hiter : ∀ n, mbpIter n (fun y ↦ ξ (y + v)) = fun y ↦ mbpIter n ξ (y + v) := by
    intro n; induction n with
    | zero => ext y; simp
    | succ n ih => ext y; rw [mbpIter_succ, mbpIter_succ, ih, mbpStep_comp_translate]
  simp [eventuallyOccupied_iff, hiter]

lemma eventuallyOccupied_comp_swap {ξ : (ℤ × ℤ) → SiteState} {x : ℤ × ℤ} :
    EventuallyOccupied (ξ ∘ Prod.swap) x ↔ EventuallyOccupied ξ x.swap := by
  have hiter : ∀ n, mbpIter n (ξ ∘ Prod.swap) = mbpIter n ξ ∘ Prod.swap := by
    intro n; induction n with
    | zero => ext y; simp
    | succ n ih =>
      ext y
      rw [mbpIter_succ, ih, mbpStep_comp_swap, Function.comp_apply, mbpIter_succ]
      rfl
  simp [eventuallyOccupied_iff, hiter]

lemma eventuallyOccupied_comp_negFst {ξ : (ℤ × ℤ) → SiteState} {x : ℤ × ℤ} :
    EventuallyOccupied (fun z ↦ ξ (-z.1, z.2)) x ↔ EventuallyOccupied ξ (-x.1, x.2) := by
  have hiter : ∀ n, mbpIter n (fun z ↦ ξ (-z.1, z.2)) = fun z ↦ mbpIter n ξ (-z.1, z.2) := by
    intro n; induction n with
    | zero => ext y; simp
    | succ n ih => ext y; rw [mbpIter_succ, mbpIter_succ, ih, mbpStep_comp_negFst]
  simp [eventuallyOccupied_iff, hiter]

lemma eventuallyOccupied_comp_negSnd {ξ : (ℤ × ℤ) → SiteState} {x : ℤ × ℤ} :
    EventuallyOccupied (fun z ↦ ξ (z.1, -z.2)) x ↔ EventuallyOccupied ξ (x.1, -x.2) := by
  have hiter : ∀ n, mbpIter n (fun z ↦ ξ (z.1, -z.2)) = fun z ↦ mbpIter n ξ (z.1, -z.2) := by
    intro n; induction n with
    | zero => ext y; simp
    | succ n ih => ext y; rw [mbpIter_succ, mbpIter_succ, ih, mbpStep_comp_negSnd]
  simp [eventuallyOccupied_iff, hiter]

end Papers.arxiv_2503_15746
