module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Arnault, Philippe Gaborit, Nicolas
   Saussay, "On the Generalization of Kitaev Codes as Generalized Bicycle Codes",
   arXiv:2504.18360 (v1), https://arxiv.org/abs/2504.18360. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_18360.GridCycles

/-!
# Proof of Theorem 2.2 and Corollary 3.4

This module formalizes Section III.E (`\label{sec: end of main theorem}`, `main.tex` lines 600–638)
of François Arnault, Philippe Gaborit, and Nicolas Saussay, *On the Generalization of Kitaev Codes
as Generalized Bicycle Codes* (`arXiv:2504.18360v1`):

1. **Cycle Extraction in $\ker \mathbf{H}_X$** (`exists_closed_GWalk_of_mem_xCode`, `main.tex`
   lines 406, 612): every non-zero cycle vector $\mathbf{v} \in \ker \mathbf{H}_X$ of
   $GB(1 + x, 1 + x^\alpha, n)$ contains a non-empty simple-edge closed walk $\mathcal{C}$ in
   $\mathbb{G}$.
2. **Sharp $L^1$ and Euclidean Lattice Lower Bounds**
   (`exists_mem_gbLattice_l1Norm_le_hammingNorm_of_mem_stdGBCode_nontrivialZLogical`,
   `shortestVector_le_hammingNorm_of_mem_stdGBCode_nontrivialZLogical`,
   `shortestVector_le_hammingNorm_of_mem_stdGBCode_nontrivialXLogical`, `main.tex` lines 612–622):
   every non-trivial logical codeword $\mathbf{v}$ of $GB(1 + x, 1 + x^\alpha, n)$ satisfies
   $\|P_r\|_1 \le \mathrm{wt}(\mathbf{v})$ for some $P_r \in \mathbb{L} \setminus \{(0, 0)\}$, and
   in particular $\lambda(\mathbb{L}) \le \mathrm{wt}(\mathbf{v})$.
3. **Theorem 2.2** (`\label{thm:main_theorem}`, `\label{borne_inf_distance_GB}`,
   `shortestVector_le_stdGBCode_minDistance`, `main.tex` lines 318–326, 600–623): for $n \ge 6$
   and $1 \le \alpha \le n - 1$,
   $$d(GB(1 + x, 1 + x^\alpha, n)) \ge \lambda(\mathbb{Z}(n, 0) \oplus \mathbb{Z}(-\alpha, 1)).$$
4. **Corollary 3.4** (`\label{corollary: corollary of main thm}`,
   `shortestVector_le_gbCode_minDistance_of_coprime`, `main.tex` lines 629–637): extension of
   Theorem 2.2 to $GB(1 + x^u, 1 + x^v, n)$ when $n > \max(6, u, v)$ and $\gcd(u, n) = 1$.

## Source correspondence

* Section III.B & III.E (`main.tex` lines 406, 612) ↔ `exists_closed_GWalk_of_mem_xCode`.
* Proof of Theorem 2.2 (`main.tex` lines 600–623, `\label{thm:main_theorem}`,
  `\label{borne_inf_distance_GB}`) ↔
  `exists_mem_gbLattice_l1Norm_le_hammingNorm_of_mem_stdGBCode_nontrivialZLogical`,
  `shortestVector_le_hammingNorm_of_mem_stdGBCode_nontrivialZLogical`,
  `shortestVector_le_hammingNorm_of_mem_stdGBCode_nontrivialXLogical`,
  `shortestVector_le_stdGBCode_minDistance_of_lt`, `shortestVector_le_stdGBCode_minDistance`.
* Corollary 3.4 (`main.tex` lines 629–637, `\label{corollary: corollary of main thm}`) ↔
  `shortestVector_le_gbCode_minDistance_of_coprime`.
-/

public section

namespace Papers.arxiv_2504_18360

open Matrix Polynomial InformationTheory
open PaperLib

/-! ### Section 1: Cycle Extraction in `ker H_X` (`main.tex` lines 406, 612) -/

private theorem exists_stepEdge_of_mem_cocycleEdges {n α : ℕ} {p : ZMod n} {e : GBEdge n}
    (he : e ∈ cocycleEdges n α p) :
    ∃ d : StepDir, stepEdge n α p d = e := by
  rw [mem_cocycleEdges_iff] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨.posOne, by simp⟩
  · exact ⟨.negOne, by simp⟩
  · exact ⟨.posAlpha, by simp⟩
  · exact ⟨.negAlpha, by simp⟩

private theorem exists_start_stepEdge (n α : ℕ) (e : GBEdge n) :
    ∃ (x : ZMod n) (d : StepDir), stepEdge n α x d = e := by
  cases e with
  | inl k => exact ⟨k, .posOne, by simp⟩
  | inr k => exact ⟨k, .posAlpha, by simp⟩

private theorem edgesAux_append (n α : ℕ) (x : ZMod n) (ds₁ ds₂ : List StepDir) :
    GWalk.edgesAux n α x (ds₁ ++ ds₂) =
      GWalk.edgesAux n α x ds₁ ++
        GWalk.edgesAux n α (ds₁.foldl (fun y d ↦ y + stepZMod n α d) x) ds₂ := by
  induction ds₁ generalizing x with
  | nil => simp
  | cons d ds₁ ih => simp [ih]

private theorem GWalk.length_le_hammingNorm_of_nodup {n α : ℕ} [NeZero n]
    {v : GBEdge n → ZMod 2} (W : GWalk n α) (hW_nodup : W.edges.Nodup)
    (hW_sub : ∀ e ∈ W.edges, e ∈ edgeSupport v) :
    W.length ≤ hammingNorm v := by
  rw [← card_edgeSupport_eq_hammingNorm, ← W.edges_length, ← List.toFinset_card_of_nodup hW_nodup]
  exact Finset.card_le_card fun e he ↦ hW_sub e (List.mem_toFinset.mp he)

private theorem GWalk.exists_step_extension_of_not_isClosed {n α : ℕ} [NeZero n]
    (hn : 1 < n) (hα1 : 1 ≤ α) (hα2 : α < n)
    {v : GBEdge n → ZMod 2} (hv : v ∈ (stdGBCode n α).xCode)
    (W : GWalk n α) (hW_nodup : W.edges.Nodup)
    (hW_sub : ∀ e ∈ W.edges, e ∈ edgeSupport v) (hW_open : ¬W.IsClosed) :
    ∃ d : StepDir,
      let W' : GWalk n α := ⟨W.start, W.steps ++ [d]⟩
      W'.length = W.length + 1 ∧ W'.edges.Nodup ∧ ∀ e ∈ W'.edges, e ∈ edgeSupport v := by
  have hne : W.start ≠ W.endVertex := Ne.symm (mt W.isClosed_iff.mpr hW_open)
  have hvk : (stdGBCode n α).hX *ᵥ v = 0 := (stdGBCode n α).mem_xCode_iff.mp hv
  have hmul : ((stdGBCode n α).hX *ᵥ (v + W.edgeVec)) W.endVertex = 1 := by
    rw [mulVec_add, Pi.add_apply, hvk, Pi.zero_apply, zero_add,
      W.stdGBCode_hX_mulVec_edgeVec hn hα1 hα2, Pi.add_apply,
      Pi.single_eq_of_ne' hne, Pi.single_eq_same, zero_add]
  rw [stdGBCode_hX_mulVec_apply hn hα1 hα2] at hmul
  obtain ⟨e', he'_coc, he'_ne⟩ :=
    Finset.exists_ne_zero_of_sum_ne_zero (hmul.symm ▸ one_ne_zero)
  have he'_supp : e' ∈ symmDiff (edgeSupport v) W.edges.toFinset := by
    rw [← W.edgeXor_eq_toFinset_of_nodup hW_nodup, ← edgeSupport_indicatorVec W.edgeXor,
      ← W.edgeVec_def, ← edgeSupport_add, mem_edgeSupport_iff_ne_zero]
    exact he'_ne
  have he'_in_v : e' ∈ edgeSupport v ∧ e' ∉ W.edges := by
    rw [Finset.mem_symmDiff, List.mem_toFinset] at he'_supp
    rcases he'_supp with h1 | ⟨h2, hn2⟩
    · exact h1
    · exact False.elim (hn2 (hW_sub e' h2))
  obtain ⟨d, hd⟩ := exists_stepEdge_of_mem_cocycleEdges he'_coc
  refine ⟨d, ?_⟩
  dsimp only
  have hedges : (GWalk.mk W.start (W.steps ++ [d]) : GWalk n α).edges = W.edges ++ [e'] := by
    rw [GWalk.edges_mk, edgesAux_append, ← W.endVertex_def, ← W.edges_def,
      GWalk.edgesAux_cons, GWalk.edgesAux_nil, hd]
  refine ⟨by simp [GWalk.length_def], ?_, ?_⟩
  · rw [hedges, List.nodup_append]
    refine ⟨hW_nodup, List.nodup_singleton e', fun a ha b hb hab ↦ ?_⟩
    rw [List.mem_singleton] at hb
    subst hb hab
    exact he'_in_v.2 ha
  · intro e he
    rw [hedges, List.mem_append, List.mem_singleton] at he
    rcases he with heW | rfl
    · exact hW_sub e heW
    · exact he'_in_v.1

private theorem exists_closed_GWalk_of_walk {n α : ℕ} [NeZero n]
    (hn : 1 < n) (hα1 : 1 ≤ α) (hα2 : α < n)
    {v : GBEdge n → ZMod 2} (hv : v ∈ (stdGBCode n α).xCode) :
    ∀ (k : ℕ) (W : GWalk n α),
      hammingNorm v - W.length ≤ k →
      1 ≤ W.length →
      W.edges.Nodup →
      (∀ e ∈ W.edges, e ∈ edgeSupport v) →
      ∃ C : GWalk n α,
        1 ≤ C.length ∧ C.IsClosed ∧ C.edges.Nodup ∧ ∀ e ∈ C.edges, e ∈ edgeSupport v := by
  intro k
  induction k with
  | zero =>
    intro W hk hlen hnodup hsub
    by_cases hC : W.IsClosed
    · exact ⟨W, hlen, hC, hnodup, hsub⟩
    · obtain ⟨d, hlen', hnodup', hsub'⟩ :=
        W.exists_step_extension_of_not_isClosed hn hα1 hα2 hv hnodup hsub hC
      have hle := GWalk.length_le_hammingNorm_of_nodup ⟨W.start, W.steps ++ [d]⟩ hnodup' hsub'
      omega
  | succ k ih =>
    intro W hk hlen hnodup hsub
    by_cases hC : W.IsClosed
    · exact ⟨W, hlen, hC, hnodup, hsub⟩
    · obtain ⟨d, hlen', hnodup', hsub'⟩ :=
        W.exists_step_extension_of_not_isClosed hn hα1 hα2 hv hnodup hsub hC
      exact ih ⟨W.start, W.steps ++ [d]⟩ (by omega) (by omega) hnodup' hsub'

/-- From any non-zero cycle vector `v ∈ (stdGBCode n α).xCode`, one can extract a non-empty
simple-edge closed walk `C : GWalk n α` supported inside `edgeSupport v`
(`main.tex` Section III.B and III.E, lines 406, 612). -/
theorem exists_closed_GWalk_of_mem_xCode {n α : ℕ} [NeZero n]
    (hn : 1 < n) (hα1 : 1 ≤ α) (hα2 : α < n)
    {v : GBEdge n → ZMod 2} (hv : v ∈ (stdGBCode n α).xCode) (hne : v ≠ 0) :
    ∃ C : GWalk n α,
      1 ≤ C.length ∧ C.IsClosed ∧ C.edges.Nodup ∧ ∀ e ∈ C.edges, e ∈ edgeSupport v := by
  have hsupp_ne : (edgeSupport v).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    apply hne
    rw [← indicatorVec_edgeSupport v, hemp, indicatorVec_empty]
  obtain ⟨e₀, he₀⟩ := hsupp_ne
  obtain ⟨x₀, d₀, hd₀⟩ := exists_start_stepEdge n α e₀
  let W₀ : GWalk n α := ⟨x₀, [d₀]⟩
  have hW₀_edges : W₀.edges = [e₀] := by
    simp [W₀, hd₀]
  have hW₀_nodup : W₀.edges.Nodup := by
    rw [hW₀_edges]; exact List.nodup_singleton e₀
  have hW₀_sub : ∀ e ∈ W₀.edges, e ∈ edgeSupport v := by
    intro e he; rw [hW₀_edges, List.mem_singleton] at he; exact he ▸ he₀
  exact exists_closed_GWalk_of_walk hn hα1 hα2 hv (hammingNorm v - W₀.length) W₀
    le_rfl (by simp [W₀]) hW₀_nodup hW₀_sub

private theorem hammingNorm_add_edgeVec_add_length {n α : ℕ} [NeZero n]
    {v : GBEdge n → ZMod 2} {C : GWalk n α} (hnodup : C.edges.Nodup)
    (hsub : ∀ e ∈ C.edges, e ∈ edgeSupport v) :
    hammingNorm (v + C.edgeVec) + C.length = hammingNorm v := by
  rw [← card_edgeSupport_eq_hammingNorm, ← card_edgeSupport_eq_hammingNorm,
    edgeSupport_add, C.edgeVec_def, edgeSupport_indicatorVec,
    C.edgeXor_eq_toFinset_of_nodup hnodup]
  have hsub' : C.edges.toFinset ⊆ edgeSupport v := fun e he ↦ hsub e (List.mem_toFinset.mp he)
  have hsd : symmDiff (edgeSupport v) C.edges.toFinset = edgeSupport v \ C.edges.toFinset := by
    ext e
    simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
    exact ⟨fun h ↦ h.elim id fun ⟨h1, h2⟩ ↦ False.elim (h2 (hsub' h1)),
      fun h ↦ Or.inl h⟩
  rw [hsd, ← C.edges_length, ← List.toFinset_card_of_nodup hnodup,
    Finset.card_sdiff_add_card_eq_card hsub']

/-! ### Section 2: Sharp `L¹` Bound, Theorem 2.2, and Corollary 3.4 -/

/-- **Sharp `L¹` lattice lower bound** (`main.tex` Proof of Theorem 2.2, lines 473, 612–622):
every non-trivial codeword `v ∈ (stdGBCode n α).nontrivialZLogicalSet` (i.e.
`v ∈ ker H_X \ rs(H_Z)`) admits a non-zero lattice vector `p ∈ gbLattice n α` whose `L¹` norm
satisfies `l1Norm p ≤ hammingNorm v`. -/
theorem exists_mem_gbLattice_l1Norm_le_hammingNorm_of_mem_stdGBCode_nontrivialZLogical
    {n α : ℕ} [NeZero n] (hn : 1 < n) (hα1 : 1 ≤ α) (hα2 : α < n) :
    ∀ {v : GBEdge n → ZMod 2}, v ∈ (stdGBCode n α).nontrivialZLogicalSet →
      ∃ p ∈ gbLattice n (α : ℤ), p ≠ 0 ∧ l1Norm p ≤ hammingNorm v := by
  suffices h : ∀ (w : ℕ) (v : GBEdge n → ZMod 2),
      hammingNorm v = w → v ∈ (stdGBCode n α).nontrivialZLogicalSet →
      ∃ p ∈ gbLattice n (α : ℤ), p ≠ 0 ∧ l1Norm p ≤ w by
    intro v hv; exact h (hammingNorm v) v rfl hv
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro v hvw hv
    rw [CSSCode.mem_nontrivialZLogicalSet_iff] at hv
    have hvne : v ≠ 0 := fun h0 ↦ hv.2 (h0 ▸ (stdGBCode n α).zStabilizer.zero_mem)
    obtain ⟨C, hClen, hCclosed, hCnodup, hCsub⟩ :=
      exists_closed_GWalk_of_mem_xCode hn hα1 hα2 hv.1 hvne
    have hsum := hammingNorm_add_edgeVec_add_length hCnodup hCsub
    by_cases hface : C.edgeVec ∈ (stdGBCode n α).zStabilizer
    · have hv'_ker : v + C.edgeVec ∈ (stdGBCode n α).xCode :=
        (stdGBCode n α).xCode.add_mem hv.1 (C.edgeVec_mem_xCode_of_isClosed hn hα1 hα2 hCclosed)
      have hv'_not_face : v + C.edgeVec ∉ (stdGBCode n α).zStabilizer := by
        intro hmem
        have hv_eq : v + C.edgeVec + C.edgeVec = v := by
          ext e
          simp only [Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]
        exact hv.2 (hv_eq ▸ (stdGBCode n α).zStabilizer.add_mem hmem hface)
      have hlt : hammingNorm (v + C.edgeVec) < w := by omega
      obtain ⟨p, hp_lat, hp_ne, hp_le⟩ :=
        ih (hammingNorm (v + C.edgeVec)) hlt (v + C.edgeVec) rfl
          ((stdGBCode n α).mem_nontrivialZLogicalSet_iff.mpr ⟨hv'_ker, hv'_not_face⟩)
      exact ⟨p, hp_lat, hp_ne, hp_le.trans hlt.le⟩
    · obtain ⟨hlat, hne0⟩ := C.z2Endpoint_mem_gbLattice_and_ne_zero_of_isClosed hCclosed hface
      exact ⟨C.z2Endpoint, hlat, hne0, C.l1Norm_z2Endpoint_le_length.trans (by omega)⟩

/-- Every non-trivial codeword `v ∈ (stdGBCode n α).nontrivialZLogicalSet` has Hamming weight at
least `EuclideanLattice.shortestVector (gbEuclideanLattice n α)`
(`main.tex` Proof of Theorem 2.2, lines 612–622). -/
theorem shortestVector_le_hammingNorm_of_mem_stdGBCode_nontrivialZLogical {n α : ℕ} [NeZero n]
    (hn : 1 < n) (hα1 : 1 ≤ α) (hα2 : α < n)
    {v : GBEdge n → ZMod 2} (hv : v ∈ (stdGBCode n α).nontrivialZLogicalSet) :
    EuclideanLattice.shortestVector (gbEuclideanLattice n (α : ℤ)) ≤ (hammingNorm v : ℝ) := by
  obtain ⟨p, hlat, hne0, hl1⟩ :=
    exists_mem_gbLattice_l1Norm_le_hammingNorm_of_mem_stdGBCode_nontrivialZLogical hn hα1 hα2 hv
  calc
    EuclideanLattice.shortestVector (gbEuclideanLattice n (α : ℤ)) ≤ ‖z2ToEuclidean p‖ :=
      shortestVector_gbEuclideanLattice_le hlat hne0
    _ ≤ (l1Norm p : ℝ) := norm_z2ToEuclidean_le_l1Norm p
    _ ≤ (hammingNorm v : ℝ) := Nat.cast_le.mpr hl1

/-- Every non-trivial codeword `v ∈ (stdGBCode n α).nontrivialXLogicalSet` has Hamming weight at
least `EuclideanLattice.shortestVector (gbEuclideanLattice n α)`
(`main.tex` lines 212, 612–622). -/
theorem shortestVector_le_hammingNorm_of_mem_stdGBCode_nontrivialXLogical {n α : ℕ} [NeZero n]
    (hn : 1 < n) (hα1 : 1 ≤ α) (hα2 : α < n)
    {v : GBEdge n → ZMod 2} (hv : v ∈ (stdGBCode n α).nontrivialXLogicalSet) :
    EuclideanLattice.shortestVector (gbEuclideanLattice n (α : ℤ)) ≤ (hammingNorm v : ℝ) := by
  let e := gbCode_permEquiv_swapXZ n (1 + X) (1 + X ^ α)
  let v' : GBEdge n → ZMod 2 := v ∘ e.eQ
  have hv_swap : v ∈ (stdGBCode n α).swapXZ.nontrivialZLogicalSet := by
    rw [CSSCode.nontrivialZLogicalSet_swapXZ]; exact hv
  have hv'_mem : v' ∈ (stdGBCode n α).nontrivialZLogicalSet := by
    rw [CSSCode.mem_nontrivialZLogicalSet_iff] at hv_swap ⊢
    have hx : (stdGBCode n α).xCode =
        (stdGBCode n α).swapXZ.xCode.map
          (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.eQ).toLinearMap := by
      rw [stdGBCode_def]; exact e.xCode_eq_map
    have hz : (stdGBCode n α).zStabilizer =
        (stdGBCode n α).swapXZ.zStabilizer.map
          (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.eQ).toLinearMap := by
      rw [stdGBCode_def]; exact e.zStabilizer_eq_map
    refine ⟨?_, ?_⟩
    · rw [hx]; exact ⟨v, hv_swap.1, rfl⟩
    · intro hmem
      rw [hz] at hmem
      obtain ⟨w, hw, hweq⟩ := hmem
      have hvw : w = v := by
        funext i
        have h1 := congrFun hweq (e.eQ.symm i)
        simpa [v', LinearEquiv.funCongrLeft] using h1
      exact hv_swap.2 (hvw ▸ hw)
  have hwt : hammingNorm v' = hammingNorm v := by
    simp only [hammingNorm, v']
    refine Finset.card_bij (fun i _ ↦ e.eQ i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ e.eQ.injective h)
      (fun j hj ↦ ⟨e.eQ.symm j, ?_, e.eQ.apply_symm_apply j⟩)
    · simpa using hi
    · simpa using hj
  rw [← hwt]
  exact shortestVector_le_hammingNorm_of_mem_stdGBCode_nontrivialZLogical hn hα1 hα2 hv'_mem

/-- For `1 < n` and `1 ≤ α < n`, the minimum distance of `stdGBCode n α = GB(1 + x, 1 + x^α, n)`
is bounded below by `EuclideanLattice.shortestVector (gbEuclideanLattice n α)`
(`main.tex` Theorem 2.2, lines 318–326, 600–622). -/
theorem shortestVector_le_stdGBCode_minDistance_of_lt {n α : ℕ} [NeZero n]
    (hn : 1 < n) (hα1 : 1 ≤ α) (hα2 : α < n) :
    EuclideanLattice.shortestVector (gbEuclideanLattice n (α : ℤ)) ≤
      ((stdGBCode n α).minDistance : ℝ) := by
  have hdim : 0 < (stdGBCode n α).logicalDim := by
    rw [stdGBCode_logicalDim]; omega
  obtain ⟨v, hv, hvw⟩ := (stdGBCode n α).exists_hammingNorm_eq_zMinDistance hdim
  rw [stdGBCode_def, gbCode_minDistance_eq_zMinDistance, ← stdGBCode_def, ← hvw]
  exact shortestVector_le_hammingNorm_of_mem_stdGBCode_nontrivialZLogical hn hα1 hα2 hv

/-- **Theorem 2.2** (`\label{thm:main_theorem}`, `\label{borne_inf_distance_GB}`,
`main.tex` lines 318–326, 600–623):
For $A = 1 + x$, $B = 1 + x^\alpha$, $n \ge 6$, and $1 \le \alpha \le n - 1$,
$$d(GB(A, B, n)) \ge \lambda(\mathbb{Z}(n, 0) \oplus \mathbb{Z}(-\alpha, 1)).$$ -/
theorem shortestVector_le_stdGBCode_minDistance {n α : ℕ} [NeZero n]
    (hn : 6 ≤ n) (hα1 : 1 ≤ α) (hα2 : α ≤ n - 1) :
    EuclideanLattice.shortestVector (gbEuclideanLattice n (α : ℤ)) ≤
      ((stdGBCode n α).minDistance : ℝ) :=
  shortestVector_le_stdGBCode_minDistance_of_lt (by omega) hα1 (by omega)

/-- **Corollary 3.4** (`\label{corollary: corollary of main thm}`, `main.tex` lines 629–637):
For $A = 1 + x^u$ and $B = 1 + x^v$ two polynomials of weight two (so $1 \le v < n$), if
$n > \max(6, u, v)$ is relatively prime with $u$, then
$$d(GB(A, B, n)) \ge \lambda(\mathbb{Z}(n, 0) \oplus \mathbb{Z}(-\alpha, 1))$$
where $\alpha = (v \bmod n) \cdot (u \bmod n)^{-1} \bmod n$. -/
theorem shortestVector_le_gbCode_minDistance_of_coprime {n u v : ℕ} [NeZero n]
    (hn : max 6 (max u v) < n) (hv : 1 ≤ v) (hcop : Nat.Coprime u n) :
    EuclideanLattice.shortestVector
        (gbEuclideanLattice n ((((v : ZMod n) * (u : ZMod n)⁻¹).val : ℕ) : ℤ)) ≤
      ((gbCode n (1 + X ^ u) (1 + X ^ v)).minDistance : ℝ) := by
  rw [gbCode_minDistance_one_add_X_pow_eq_inv n hcop v, ← stdGBCode_def]
  set α := ((v : ZMod n) * (u : ZMod n)⁻¹).val
  have hα_lt : α < n := ZMod.val_lt _
  have hv_lt : v < n := by omega
  have hv_ne : (v : ZMod n) ≠ 0 := by
    intro h0
    have hval := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt hv_lt, ZMod.val_zero] at hval
    omega
  have hu_unit : (u : ZMod n) * (u : ZMod n)⁻¹ = 1 :=
    ZMod.coe_unitOfCoprime u hcop ▸ Units.mul_inv (ZMod.unitOfCoprime u hcop)
  have hprod_ne : (v : ZMod n) * (u : ZMod n)⁻¹ ≠ 0 := fun h0 ↦ by
    have h := congrArg (· * (u : ZMod n)) h0
    rw [mul_assoc, mul_comm (u : ZMod n)⁻¹, hu_unit, mul_one, zero_mul] at h
    exact hv_ne h
  have hα1 : 1 ≤ α := Nat.one_le_iff_ne_zero.mpr ((ZMod.val_ne_zero _).mpr hprod_ne)
  exact shortestVector_le_stdGBCode_minDistance_of_lt (by omega) hα1 hα_lt

/-! ### Section 3: Non-Vacuity Witnesses -/

/-- Non-vacuity witness for **Theorem 2.2** on the `[|26, 2, 5|]` code `GB(1 + x, 1 + x^5, 13)`
(`main.tex` Table I). -/
theorem mainTheorem_nonvacuity :
    6 ≤ 13 ∧ 1 ≤ 5 ∧ 5 ≤ 13 - 1 ∧
      Fintype.card (ZMod 13 ⊕ ZMod 13) = 26 ∧
      (stdGBCode 13 5).logicalDim = 2 ∧
      EuclideanLattice.shortestVector (gbEuclideanLattice 13 5) ≤
        ((stdGBCode 13 5).minDistance : ℝ) :=
  ⟨by decide, by decide, by decide, by decide, stdGBCode_logicalDim 13 5,
    shortestVector_le_stdGBCode_minDistance (by decide) (by decide) (by decide)⟩

/-- Non-vacuity witness for **Corollary 3.4** on `GB(1 + x^9, 1 + x^6, 13)`, where
`6 * 9⁻¹ ≡ 5 (mod 13)`. -/
theorem corollary_nonvacuity :
    max 6 (max 9 6) < 13 ∧ 1 ≤ 6 ∧ Nat.Coprime 9 13 ∧
      (((6 : ZMod 13) * (9 : ZMod 13)⁻¹).val = 5) ∧
      EuclideanLattice.shortestVector (gbEuclideanLattice 13 5) ≤
        ((gbCode 13 (1 + X ^ 9) (1 + X ^ 6)).minDistance : ℝ) := by
  have hinv : (9 : ZMod 13)⁻¹ = 3 := by
    have h9 : (9 : ZMod 13) * 3 = 1 := rfl
    have hinv9 : (9 : ZMod 13)⁻¹ * (9 : ZMod 13) = 1 := by
      have hne9 : (9 : ZMod 13) ≠ 0 := by decide
      have : Fact (Nat.Prime 13) := ⟨by decide⟩
      exact inv_mul_cancel₀ hne9
    have hmul : (9 : ZMod 13)⁻¹ * ((9 : ZMod 13) * 3) = (9 : ZMod 13)⁻¹ * 1 :=
      congrArg ((9 : ZMod 13)⁻¹ * ·) h9
    rw [← mul_assoc, hinv9, one_mul, mul_one] at hmul
    exact hmul.symm
  have hα : ((6 : ZMod 13) * (9 : ZMod 13)⁻¹).val = 5 := by
    rw [hinv]; rfl
  refine ⟨by decide, by decide, by decide, hα, ?_⟩
  have h := shortestVector_le_gbCode_minDistance_of_coprime (n := 13) (u := 9) (v := 6)
    (by decide) (by decide) (by decide)
  simpa [hα] using h

end Papers.arxiv_2504_18360
