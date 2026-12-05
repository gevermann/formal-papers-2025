module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Koch, Paul J. Truman, "Constructing
   skew bracoids via abelian maps, and solutions to the {Y}ang-{B}axter equation",
   arXiv:2501.17624, https://arxiv.org/abs/2501.17624. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17624.Section2

/-!
# Brace Blocks from $\mathrm{fix}(\psi)$ and YBE Solutions (`arXiv:2501.17624`, Section 3)

This module formalizes Section 3 of Alan Koch and Paul J. Truman, *Constructing skew bracoids via
abelian maps, and solutions to the Yang--Baxter equation* (`arXiv:2501.17624`):

- **Lemma `lemmy`**: for $\psi \in \mathrm{Ab}(G)$ and the brace-block sequence
  $\{\psi_n : n \ge 0\}$, $\phi_n = \phi^n$ for all $n \ge 0$ (`phi_iter_eq_iterate`).
- **Proposition `proppy`** (with $n \ge 1$ — see `README.md#formalization-notes`):
  $H = \mathrm{fix}(\psi)$ satisfies
  $[G, \phi_n(H)] \le H$ and is a strong left ideal of $(G, \circ_n, \cdot)$ for all $n \ge 1$,
  while at $n = 0$ on the $D_4$ example `d4AbelianMap`, $\mathrm{fix}(\psi)$ fails to be normal in
  $D_4$ and hence is not a strong left ideal of $(D_4, \circ_0, \cdot) = (D_4, \cdot, \cdot)$
  (`proppy_counterexample_zero_d4`).
- **Corollary 3.3**: for every $n \ge 0$, $(G, \cdot, \phi^n(G), \cdot, \odot_n)$ is a skew
  bracoid with $g \odot_n \phi^n(x) = \phi^n(g x)$ (`phiIterRangeBracoid`,
  `phiIterRangeBracoid_smul_phi_iter`).
- **Example 3.4 ($D_4 \times D_4$)**: for $\psi(r, 1) = \psi(1, t) = 1$, $\psi(s, 1) = (1, u)$,
  $\psi(1, u) = (s, 1)$, we have $\mathrm{fix}(\psi) = \langle (s, u) \rangle$,
  $\phi(G) = \langle (r, 1), (1, t), (s, u) \rangle$, and $\phi^n(G) = \langle (r, 1), (1, t)
  \rangle$ for all $n \ge 2$ (`d4ProdAbelianMap`).
- **Proposition `YBE1` & Theorem C(1)**: if $\psi \in \mathrm{Ab}(G)$ is idempotent, then
  `phiRangeBracoid ψ` contains the skew brace $K = \phi(G) \le (G, \cdot)$
  (`phiRangeContainsBrace`), yielding the right non-degenerate set-theoretic Yang--Baxter solution
  $$R(x, y) = (\psi(x) \phi(y) \psi(x^{-1}),\; \psi(x) \phi(y)^{-1} \psi(x^{-1}) x y)
            = (\psi(x) \phi(y) \psi(x^{-1}),\; \psi(x) \phi(y)^{-1} \phi(x^{-1})^{-1} y)$$
  (`ybe1Map`, `isRightNondegenerateYBESolution_ybe1Map`).
- **Remark 3.6 & Theorem C commentary**: for idempotent $\psi \in \mathrm{Ab}(G)$, `ybe1Map ψ`
  is left non-degenerate if and only if $\psi$ is fixed-point free (which for idempotent $\psi$ is
  equivalent to $\psi = 1$ and $\phi = \mathrm{id}$), and $\phi^n = \phi$ for all $n \ge 1$ so
  higher $n$ produce the same bracoid.

## Main declarations

- `Papers.arxiv_2501_17624.phi_iter_eq_iterate`: Lemma 3.2.
- `Papers.arxiv_2501_17624.commutatorPhiLe_iter_fixedSubgroup`,
  `Papers.arxiv_2501_17624.isStrongLeftIdeal_iter_fixedSubgroup`: Proposition 3.1 ($n \ge 1$).
- `Papers.arxiv_2501_17624.proppy_counterexample_zero_d4`: counterexample at $n = 0$ on $D_4$.
- `Papers.arxiv_2501_17624.phiIterRangeBracoid`,
  `Papers.arxiv_2501_17624.phiIterRangeBracoid_smul_phi_iter`: Corollary 3.3 for all $n \ge 0$.
- `Papers.arxiv_2501_17624.d4ProdAbelianMap`,
  `Papers.arxiv_2501_17624.d4ProdAbelianMap_fixedSubgroup_eq`,
  `Papers.arxiv_2501_17624.d4ProdAbelianMap_phi_range_eq`,
  `Papers.arxiv_2501_17624.d4ProdAbelianMap_phi_iter_range_eq`: Example 3.4 ($D_4 \times D_4$).
- `Papers.arxiv_2501_17624.phiRangeContainsBrace`,
  `Papers.arxiv_2501_17624.ybe1Map`,
  `Papers.arxiv_2501_17624.isRightNondegenerateYBESolution_ybe1Map`,
  `Papers.arxiv_2501_17624.isLeftNondegenerateYBESolution_ybe1Map_iff`: Proposition 3.5 and
  Remark 3.6.

## Source correspondence

- `Bracoids_and_Abelian_Maps.tex` Section 3 (Proposition 3.1, Lemma 3.2,
  Corollary 3.3, Example 3.4, Proposition 3.5, Remark 3.6).
-/

@[expose] public section

namespace Papers.arxiv_2501_17624

open Group Group.AbelianMap Group.AbelianMap.BiSkew

section BraceBlockBracoids

variable {G : Type*} [Group G] (ψ : AbelianMap G G)

/-- For every $n \ge 0$, the map $\phi_n(g) = g \psi_n(g^{-1})$ associated to the $n$-th
brace-block abelian map $\psi_n$ equals the $n$-fold iterate $\phi^n$. -/
theorem phi_iter_eq_iterate (n : ℕ) (g : G) : (ψ.iter n).phi g = ψ.phi^[n] g :=
  ψ.phi_iter n g

/-- For $n \ge 1$ and $h \in \mathrm{fix}(\psi)$, $\phi^n(h) = 1$. -/
theorem phi_iterate_eq_one_of_mem_fixedSubgroup {n : ℕ} (hn : 1 ≤ n) {h : G}
    (hh : h ∈ ψ.fixedSubgroup) :
    ψ.phi^[n] h = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k with
  | zero =>
    simpa only [Nat.zero_add, Function.iterate_one] using
      (ψ.phi_eq_one_iff h).mpr ((mem_fixedSubgroup ψ).mp hh)
  | succ m ih =>
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, Function.iterate_succ_apply', ih, ψ.phi_one]

/-- For all $n \ge 1$, the fixed-point subgroup satisfies
$[G, \phi_n(\mathrm{fix}(\psi))] \le \mathrm{fix}(\psi)$. -/
theorem commutatorPhiLe_iter_fixedSubgroup {n : ℕ} (hn : 1 ≤ n) :
    commutatorPhiLe (ψ.iter n) ψ.fixedSubgroup := by
  intro g h hh
  rw [ψ.phi_iter n h, phi_iterate_eq_one_of_mem_fixedSubgroup ψ hn hh]
  simp only [mul_one, mul_inv_cancel, inv_one, ψ.fixedSubgroup.one_mem]

/-- For all $n \ge 1$, $H = \mathrm{fix}(\psi)$ is a strong left ideal of $(G, \circ_n, \cdot)$. -/
theorem isStrongLeftIdeal_iter_fixedSubgroup {n : ℕ} (hn : 1 ≤ n) :
    (subbraceSwapOfCommutatorPhiLe (ψ.iter n) ψ.fixedSubgroup
      (commutatorPhiLe_iter_fixedSubgroup ψ hn)).IsStrongLeftIdeal :=
  isStrongLeftIdeal_subbraceSwapOfCommutatorPhiLe (ψ.iter n) ψ.fixedSubgroup
    (commutatorPhiLe_iter_fixedSubgroup ψ hn)

/-- Counterexample on $D_4$ at $n = 0$: for `d4AbelianMap`, $\mathrm{fix}(\psi) = \langle r s
\rangle$ is not normal in $D_4$, and therefore is not a strong left ideal of
$(D_4, \circ_0, \cdot) = (D_4, \cdot, \cdot)$. -/
theorem proppy_counterexample_zero_d4 :
    ¬ ∃ S : SkewLeftBrace.Subbrace (BiSkewBrace.Swap (BiSkew (d4AbelianMap.iter 0))),
        (∀ x, x ∈ S ↔ x.val.val ∈ d4AbelianMap.fixedSubgroup) ∧ S.IsStrongLeftIdeal := by
  rw [isStrongLeftIdeal_swap_iff_commutatorPhiLe]
  intro hC
  have hmem : (DihedralGroup.r 1 * DihedralGroup.sr 0 : DihedralGroup 4) ∈
      d4AbelianMap.fixedSubgroup := by
    rw [d4AbelianMap_fixedSubgroup_eq]
    exact Subgroup.subset_closure (Set.mem_singleton _)
  have hc := hC (DihedralGroup.r 1) (DihedralGroup.r 1 * DihedralGroup.sr 0) hmem
  rw [mem_fixedSubgroup, d4AbelianMap.phi_iter 0, Function.iterate_zero, id_eq] at hc
  revert hc
  decide

/-- For every $n \ge 0$, $(G, \cdot, \phi^n(G), \cdot, \odot_n)$ is a skew bracoid, where
$\phi^n(G) = \mathrm{im}(\phi_n) \le (G, \cdot)$ and $g \odot_n \phi^n(x) = \phi^n(g x)$. -/
@[instance_reducible] def phiIterRangeBracoid (n : ℕ) :
    SkewBracoid G (Additive (phiHom (ψ.iter n)).range) :=
  phiRangeBracoid (ψ.iter n)

/-- Action formula on `phiIterRangeBracoid`: $g \odot_n \phi^n(x) = \phi^n(g x)$ for all $n \ge 0$
and $g, x \in G$. -/
theorem phiIterRangeBracoid_smul_phi_iter (n : ℕ) (g x : G) :
    let _ := phiIterRangeBracoid ψ n
    g • Additive.ofMul (⟨ψ.phi^[n] x, ⟨BiSkew.of x, ψ.phi_iter n x⟩⟩ :
        (phiHom (ψ.iter n)).range) =
      Additive.ofMul ⟨ψ.phi^[n] (g * x), ⟨BiSkew.of (g * x), ψ.phi_iter n (g * x)⟩⟩ := by
  apply Additive.toMul.injective
  ext1
  change g * (ψ.phi^[n] x) * (ψ.iter n) g⁻¹ = ψ.phi^[n] (g * x)
  rw [← ψ.phi_iter n x, ← ψ.phi_iter n (g * x)]
  exact (phi_mul_eq_mul_phi_mul_psi_inv (ψ.iter n) g x).symm

end BraceBlockBracoids

section D4ProdExample

/-- Projection of $D_4$ onto $\langle s \rangle$ sending rotations to $1$ and reflections to $s$.
-/
def d4ReflectPart : DihedralGroup 4 → DihedralGroup 4
  | DihedralGroup.r _ => 1
  | DihedralGroup.sr _ => DihedralGroup.sr 0

/-- On $G = D_4 \times D_4 = \langle r, s \rangle \times \langle t, u \rangle$, the abelian map
determined by $\psi(r, 1) = \psi(1, t) = 1$, $\psi(s, 1) = (1, u)$, and $\psi(1, u) = (s, 1)$. -/
def d4ProdAbelianMap :
    AbelianMap (DihedralGroup 4 × DihedralGroup 4) (DihedralGroup 4 × DihedralGroup 4) where
  toFun p := (d4ReflectPart p.2, d4ReflectPart p.1)
  map_one' := rfl
  map_mul' p q := by
    rcases p with ⟨a, b⟩
    rcases q with ⟨c, d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  comm' p q := by
    rcases p with ⟨a, b⟩
    rcases q with ⟨c, d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- Evaluation of `d4ProdAbelianMap` on the first rotation generator $(r, 1)$. -/
theorem d4ProdAbelianMap_r_one :
    d4ProdAbelianMap (DihedralGroup.r 1, 1) = 1 := rfl

/-- Evaluation of `d4ProdAbelianMap` on the second rotation generator $(1, t)$. -/
theorem d4ProdAbelianMap_one_t :
    d4ProdAbelianMap (1, DihedralGroup.r 1) = 1 := rfl

/-- Evaluation of `d4ProdAbelianMap` on the first reflection generator $(s, 1)$. -/
theorem d4ProdAbelianMap_s_one :
    d4ProdAbelianMap (DihedralGroup.sr 0, 1) = (1, DihedralGroup.sr 0) := rfl

/-- Evaluation of `d4ProdAbelianMap` on the second reflection generator $(1, u)$. -/
theorem d4ProdAbelianMap_one_u :
    d4ProdAbelianMap (1, DihedralGroup.sr 0) = (DihedralGroup.sr 0, 1) := rfl

private theorem d4Prod_phi_eval (a b : DihedralGroup 4) :
    d4ProdAbelianMap.phi (a, b) = (a * d4ReflectPart b, b * d4ReflectPart a) := by
  change (a, b) * d4ProdAbelianMap (a⁻¹, b⁻¹) = _
  cases a <;> cases b <;> rfl

/-- For `d4ProdAbelianMap` on $D_4 \times D_4$, $\mathrm{fix}(\psi) = \langle (s, u) \rangle$. -/
theorem d4ProdAbelianMap_fixedSubgroup_eq :
    d4ProdAbelianMap.fixedSubgroup =
      Subgroup.closure {(DihedralGroup.sr 0, DihedralGroup.sr 0)} := by
  ext ⟨a, b⟩
  constructor
  · intro hab
    change d4ProdAbelianMap (a, b) = (a, b) at hab
    have hcases : (a, b) = (1, 1) ∨ (a, b) = (DihedralGroup.sr 0, DihedralGroup.sr 0) := by
      revert a b hab
      decide
    rcases hcases with h | h
    · rw [h]; exact Subgroup.one_mem _
    · rw [h]; exact Subgroup.subset_closure (Set.mem_singleton _)
  · intro hab
    refine Subgroup.closure_induction
      (p := fun p _ ↦ p ∈ d4ProdAbelianMap.fixedSubgroup)
      ?_ ?_ ?_ ?_ hab
    · intro p hp
      rw [Set.mem_singleton_iff.mp hp]
      rfl
    · exact d4ProdAbelianMap.fixedSubgroup.one_mem
    · intro x y _ _ hx hy
      exact d4ProdAbelianMap.fixedSubgroup.mul_mem hx hy
    · intro x _ hx
      exact d4ProdAbelianMap.fixedSubgroup.inv_mem hx

private def d4IsRot : DihedralGroup 4 → Bool
  | DihedralGroup.r _ => true
  | DihedralGroup.sr _ => false

private theorem d4Prod_mem_rt_closure (i j : ZMod 4) :
    ((DihedralGroup.r i, DihedralGroup.r j) : DihedralGroup 4 × DihedralGroup 4) ∈
      Subgroup.closure
        ({(DihedralGroup.r 1, 1), (1, DihedralGroup.r 1)} :
          Set (DihedralGroup 4 × DihedralGroup 4)) := by
  set S := Subgroup.closure
    ({(DihedralGroup.r 1, 1), (1, DihedralGroup.r 1)} :
      Set (DihedralGroup 4 × DihedralGroup 4))
  have hr : (DihedralGroup.r 1, (1 : DihedralGroup 4)) ∈ S :=
    Subgroup.subset_closure (by simp)
  have ht : ((1 : DihedralGroup 4), DihedralGroup.r 1) ∈ S :=
    Subgroup.subset_closure (by simp)
  have hri : (DihedralGroup.r i, (1 : DihedralGroup 4)) ∈ S := by
    fin_cases i
    · exact S.one_mem
    · exact hr
    · have h2 : ((DihedralGroup.r 1, (1 : DihedralGroup 4)) :
          DihedralGroup 4 × DihedralGroup 4) * (DihedralGroup.r 1, 1) =
          (DihedralGroup.r 2, 1) := by decide
      exact h2 ▸ S.mul_mem hr hr
    · have h3 : ((DihedralGroup.r 1, (1 : DihedralGroup 4)) :
          DihedralGroup 4 × DihedralGroup 4)⁻¹ = (DihedralGroup.r 3, 1) := by decide
      exact h3 ▸ S.inv_mem hr
  have htj : ((1 : DihedralGroup 4), DihedralGroup.r j) ∈ S := by
    fin_cases j
    · exact S.one_mem
    · exact ht
    · have h2 : (((1 : DihedralGroup 4), DihedralGroup.r 1) :
          DihedralGroup 4 × DihedralGroup 4) * (1, DihedralGroup.r 1) =
          (1, DihedralGroup.r 2) := by decide
      exact h2 ▸ S.mul_mem ht ht
    · have h3 : (((1 : DihedralGroup 4), DihedralGroup.r 1) :
          DihedralGroup 4 × DihedralGroup 4)⁻¹ = (1, DihedralGroup.r 3) := by decide
      exact h3 ▸ S.inv_mem ht
  have hprod : ((DihedralGroup.r i, (1 : DihedralGroup 4)) :
      DihedralGroup 4 × DihedralGroup 4) * (1, DihedralGroup.r j) =
      (DihedralGroup.r i, DihedralGroup.r j) := by
    simp
  exact hprod ▸ S.mul_mem hri htj

/-- For `d4ProdAbelianMap` on $D_4 \times D_4$, $\phi(G) = \langle (r, 1), (1, t), (s, u) \rangle$.
-/
theorem d4ProdAbelianMap_phi_range_eq :
    (phiHom d4ProdAbelianMap).range =
      Subgroup.closure
        {(DihedralGroup.r 1, 1), (1, DihedralGroup.r 1),
          (DihedralGroup.sr 0, DihedralGroup.sr 0)} := by
  set S := Subgroup.closure
    ({(DihedralGroup.r 1, 1), (1, DihedralGroup.r 1),
      (DihedralGroup.sr 0, DihedralGroup.sr 0)} :
      Set (DihedralGroup 4 × DihedralGroup 4))
  have hsub : Subgroup.closure
      ({(DihedralGroup.r 1, 1), (1, DihedralGroup.r 1)} :
        Set (DihedralGroup 4 × DihedralGroup 4)) ≤ S :=
    Subgroup.closure_mono (by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      rcases hx with rfl | rfl
      · left; rfl
      · right; left; rfl)
  have hsu : (DihedralGroup.sr 0, DihedralGroup.sr 0) ∈ S :=
    Subgroup.subset_closure (by simp)
  ext ⟨a, b⟩
  constructor
  · rintro ⟨⟨⟨x, y⟩⟩, hxy⟩
    change d4ProdAbelianMap.phi (x, y) = (a, b) at hxy
    rw [d4Prod_phi_eval] at hxy
    have ha : a = x * d4ReflectPart y := (congrArg Prod.fst hxy).symm
    have hb : b = y * d4ReflectPart x := (congrArg Prod.snd hxy).symm
    have hpar : d4IsRot a = d4IsRot b := by
      rw [ha, hb]
      cases x <;> cases y <;> rfl
    cases a with
    | r i =>
      cases b with
      | r j => exact hsub (d4Prod_mem_rt_closure i j)
      | sr j => simp [d4IsRot] at hpar
    | sr i =>
      cases b with
      | r j => simp [d4IsRot] at hpar
      | sr j =>
        have hdecomp : (DihedralGroup.sr i, DihedralGroup.sr j) =
            (DihedralGroup.sr 0, DihedralGroup.sr 0) *
              (DihedralGroup.r i, DihedralGroup.r j) := by
          ext <;> simp
        rw [hdecomp]
        exact S.mul_mem hsu (hsub (d4Prod_mem_rt_closure i j))
  · intro hab
    refine Subgroup.closure_induction
      (p := fun p _ ↦ p ∈ (phiHom d4ProdAbelianMap).range)
      ?_ ?_ ?_ ?_ hab
    · intro p hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨BiSkew.of (DihedralGroup.r 1, 1), by decide⟩
      · exact ⟨BiSkew.of (1, DihedralGroup.r 1), by decide⟩
      · exact ⟨BiSkew.of (DihedralGroup.sr 0, 1), by decide⟩
    · exact (phiHom d4ProdAbelianMap).range.one_mem
    · intro x y _ _ hx hy
      exact (phiHom d4ProdAbelianMap).range.mul_mem hx hy
    · intro x _ hx
      exact (phiHom d4ProdAbelianMap).range.inv_mem hx

private theorem d4ProdAbelianMap_phi_sq_eq (p : DihedralGroup 4 × DihedralGroup 4) :
    d4ProdAbelianMap.phi (d4ProdAbelianMap.phi p) =
      (match p.1 with
        | DihedralGroup.r i => DihedralGroup.r i
        | DihedralGroup.sr i => DihedralGroup.r (-i),
       match p.2 with
        | DihedralGroup.r j => DihedralGroup.r j
        | DihedralGroup.sr j => DihedralGroup.r (-j)) := by
  rcases p with ⟨a, b⟩
  cases a with
  | r i =>
    cases b with
    | r j => revert i j; decide
    | sr j => revert i j; decide
  | sr i =>
    cases b with
    | r j => revert i j; decide
    | sr j => revert i j; decide

private theorem d4ProdAbelianMap_phi_rot (i j : ZMod 4) :
    d4ProdAbelianMap.phi (DihedralGroup.r i, DihedralGroup.r j) =
      (DihedralGroup.r i, DihedralGroup.r j) := by
  revert i j; decide

private theorem d4ProdAbelianMap_phi_iter_eq_sq {n : ℕ} (hn : 2 ≤ n)
    (p : DihedralGroup 4 × DihedralGroup 4) :
    d4ProdAbelianMap.phi^[n] p = d4ProdAbelianMap.phi (d4ProdAbelianMap.phi p) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [show m + 1 + 2 = (m + 2) + 1 from rfl, Function.iterate_succ_apply', ih]
    rcases p with ⟨a, b⟩
    have hsq := d4ProdAbelianMap_phi_sq_eq (a, b)
    rw [hsq]
    cases a <;> cases b <;> exact d4ProdAbelianMap_phi_rot _ _

/-- For `d4ProdAbelianMap` on $D_4 \times D_4$, $\phi^n(G) = \langle (r, 1), (1, t) \rangle$ for
all $n \ge 2$. -/
theorem d4ProdAbelianMap_phi_iter_range_eq {n : ℕ} (hn : 2 ≤ n) :
    (phiHom (d4ProdAbelianMap.iter n)).range =
      Subgroup.closure {(DihedralGroup.r 1, 1), (1, DihedralGroup.r 1)} := by
  ext ⟨a, b⟩
  constructor
  · rintro ⟨⟨p⟩, hp⟩
    change (d4ProdAbelianMap.iter n).phi p = (a, b) at hp
    rw [d4ProdAbelianMap.phi_iter n p, d4ProdAbelianMap_phi_iter_eq_sq hn p,
      d4ProdAbelianMap_phi_sq_eq] at hp
    rcases p with ⟨x, y⟩
    cases x with
    | r i =>
      cases y with
      | r j =>
        cases hp
        exact d4Prod_mem_rt_closure i j
      | sr j =>
        cases hp
        exact d4Prod_mem_rt_closure i (-j)
    | sr i =>
      cases y with
      | r j =>
        cases hp
        exact d4Prod_mem_rt_closure (-i) j
      | sr j =>
        cases hp
        exact d4Prod_mem_rt_closure (-i) (-j)
  · intro hab
    refine Subgroup.closure_induction
      (p := fun p _ ↦ p ∈ (phiHom (d4ProdAbelianMap.iter n)).range)
      ?_ ?_ ?_ ?_ hab
    · intro p hp
      rcases hp with rfl | rfl
      · refine ⟨BiSkew.of (DihedralGroup.r 1, 1), ?_⟩
        change (d4ProdAbelianMap.iter n).phi (DihedralGroup.r 1, 1) = (DihedralGroup.r 1, 1)
        rw [d4ProdAbelianMap.phi_iter n, d4ProdAbelianMap_phi_iter_eq_sq hn]
        decide
      · refine ⟨BiSkew.of (1, DihedralGroup.r 1), ?_⟩
        change (d4ProdAbelianMap.iter n).phi (1, DihedralGroup.r 1) = (1, DihedralGroup.r 1)
        rw [d4ProdAbelianMap.phi_iter n, d4ProdAbelianMap_phi_iter_eq_sq hn]
        decide
    · exact (phiHom (d4ProdAbelianMap.iter n)).range.one_mem
    · intro x y _ _ hx hy
      exact (phiHom (d4ProdAbelianMap.iter n)).range.mul_mem hx hy
    · intro x _ hx
      exact (phiHom (d4ProdAbelianMap.iter n)).range.inv_mem hx

end D4ProdExample

section IdempotentYBE

variable {G : Type*} [Group G] (ψ : AbelianMap G G)

/-- Algebraic identity $\phi(x^{-1})^{-1} = \psi(x^{-1}) x$ for any abelian endomorphism $\psi$. -/
private lemma phi_inv_inv_eq_psi_inv_mul (x : G) :
    (ψ.phi x⁻¹)⁻¹ = ψ x⁻¹ * x := by
  rw [ψ.phi_apply, inv_inv, mul_inv_rev, inv_inv, map_inv]

/-- For idempotent $\psi \in \mathrm{Ab}(G)$, $\phi(g) \in \ker(\psi)$ for every $g \in G$. -/
private lemma psi_phi_eq_one_of_idempotent (hidem : ∀ g : G, ψ (ψ g) = ψ g) (g : G) :
    ψ (ψ.phi g) = 1 := by
  rw [ψ.phi_apply, map_mul, map_inv, map_inv, hidem, mul_inv_cancel]

/-- For idempotent $\psi \in \mathrm{Ab}(G)$, the skew bracoid $(G, \cdot, \phi(G), \cdot, \odot)$
contains the skew brace $K = \phi(G) \le (G, \cdot)$ acting regularly on $\phi(G)$. -/
def phiRangeContainsBrace (hidem : ∀ g : G, ψ (ψ g) = ψ g) :
    let _ := phiRangeBracoid ψ
    SkewBracoid.ContainsBrace G (Additive (phiHom ψ).range) :=
  let _ := phiRangeBracoid ψ
  { sub := (phiHom ψ).range
    bijective_orbit := by
      have horbit : ∀ k : (phiHom ψ).range,
          (k : G) • (0 : Additive (phiHom ψ).range) = Additive.ofMul k := by
        intro k
        obtain ⟨x, hx⟩ := k.2
        apply Additive.toMul.injective
        ext1
        change (k : G) * 1 * ψ (k : G)⁻¹ = (k : G)
        have hk : (k : G) = ψ.phi x.val := hx.symm
        rw [mul_one, hk, map_inv, psi_phi_eq_one_of_idempotent ψ hidem, inv_one, mul_one]
      constructor
      · intro k₁ k₂ h
        dsimp only at h
        rw [horbit, horbit] at h
        exact Additive.ofMul.injective h
      · intro y
        exact ⟨Additive.toMul y, horbit (Additive.toMul y)⟩ }

/-- Left component $\lambda_x(y) = \psi(x) \phi(y) \psi(x^{-1})$ of the Yang--Baxter map associated
to an idempotent abelian endomorphism $\psi$. -/
def ybe1Left (x y : G) : G :=
  ψ x * ψ.phi y * ψ x⁻¹

/-- Right component $\rho_y(x) = \psi(x) \phi(y)^{-1} \psi(x^{-1}) x y$ (equivalently
$\psi(x) \phi(y)^{-1} \phi(x^{-1})^{-1} y$) of the Yang--Baxter map associated to $\psi$. -/
def ybe1Right (y x : G) : G :=
  ψ x * (ψ.phi y)⁻¹ * ψ x⁻¹ * x * y

/-- The explicit Yang--Baxter map
$R(x, y) = (\psi(x) \phi(y) \psi(x^{-1}),\; \psi(x) \phi(y)^{-1} \psi(x^{-1}) x y)$ associated to
an idempotent abelian endomorphism $\psi$. -/
def ybe1Map (p : G × G) : G × G :=
  (ybe1Left ψ p.1 p.2, ybe1Right ψ p.2 p.1)

/-- Definitional equality for `ybe1Map`. -/
theorem ybe1Map_def : ybe1Map ψ = fun p ↦ (ybe1Left ψ p.1 p.2, ybe1Right ψ p.2 p.1) := rfl

@[simp, grind =]
theorem ybe1Map_apply (x y : G) :
    ybe1Map ψ (x, y) = (ybe1Left ψ x y, ybe1Right ψ y x) := rfl

/-- Equivalence of the two forms $\psi(x) \phi(y)^{-1} \psi(x^{-1}) x y$ and
$\psi(x) \phi(y)^{-1} \phi(x^{-1})^{-1} y$ for `ybe1Right`. -/
theorem ybe1Right_eq_prop_formula (y x : G) :
    ybe1Right ψ y x = ψ x * (ψ.phi y)⁻¹ * (ψ.phi x⁻¹)⁻¹ * y := by
  rw [ybe1Right, phi_inv_inv_eq_psi_inv_mul]
  group

/-- Identification of `ybe1Map` with the `ContainsBrace.ybeMap` of `phiRangeContainsBrace`. -/
theorem phiRangeContainsBrace_ybeMap_eq (hidem : ∀ g : G, ψ (ψ g) = ψ g) :
    let _ := phiRangeBracoid ψ
    (phiRangeContainsBrace ψ hidem).ybeMap = ybe1Map ψ := by
  let _ := phiRangeBracoid ψ
  let C := phiRangeContainsBrace ψ hidem
  have hsec : ∀ y : Additive (phiHom ψ).range,
      C.sectionFun y = ((Additive.toMul y : (phiHom ψ).range) : G) := by
    intro y
    symm
    refine (C.eq_sectionFun_iff (Additive.toMul y).2).mp ?_
    apply Additive.toMul.injective
    ext1
    change ((Additive.toMul y : (phiHom ψ).range) : G) * 1 *
        ψ ((Additive.toMul y : (phiHom ψ).range) : G)⁻¹ =
      ((Additive.toMul y : (phiHom ψ).range) : G)
    obtain ⟨w, hw⟩ := (Additive.toMul y).2
    have hy : ((Additive.toMul y : (phiHom ψ).range) : G) = ψ.phi w.val := hw.symm
    rw [mul_one, hy, map_inv, psi_phi_eq_one_of_idempotent ψ hidem, inv_one, mul_one]
  have hlam : ∀ x y : G, C.lambdaFun x y = ybe1Left ψ x y := by
    intro x y
    rw [SkewBracoid.ContainsBrace.lambdaFun_apply, hsec]
    change (x * 1 * ψ x⁻¹)⁻¹ * (x * (y * 1 * ψ y⁻¹) * ψ x⁻¹) = ψ x * ψ.phi y * ψ x⁻¹
    rw [mul_one, mul_one, ← ψ.phi_apply y, mul_inv_rev, map_inv, inv_inv]
    group
  ext ⟨x, y⟩
  · exact hlam x y
  · change (C.lambdaFun x y)⁻¹ * x * y = ybe1Right ψ y x
    rw [hlam x y, ybe1Left, ybe1Right]
    simp only [mul_inv_rev, map_inv, inv_inv]
    group

/-- For any idempotent abelian map $\psi \in \mathrm{Ab}(G)$,
$R(x, y) = (\psi(x)\phi(y)\psi(x^{-1}),\; \psi(x)\phi(y)^{-1}\psi(x^{-1}) x y)$ is a right
non-degenerate set-theoretic solution to the Yang--Baxter equation on $G$. -/
theorem isRightNondegenerateYBESolution_ybe1Map (hidem : ∀ g : G, ψ (ψ g) = ψ g) :
    YangBaxter.IsRightNondegenerateYBESolution (ybe1Map ψ) := by
  let _ := phiRangeBracoid ψ
  rw [← phiRangeContainsBrace_ybeMap_eq ψ hidem]
  exact (phiRangeContainsBrace ψ hidem).isRightNondegenerateYBESolution_ybeMap

/-- For an idempotent abelian map $\psi \in \mathrm{Ab}(G)$, $\psi$ is fixed-point free if and
only if $\psi$ is trivial ($\psi(g) = 1$ for all $g \in G$). -/
theorem isFixedPointFree_iff_eq_one_of_idempotent (hidem : ∀ g : G, ψ (ψ g) = ψ g) :
    ψ.IsFixedPointFree ↔ ∀ g : G, ψ g = 1 := by
  constructor
  · intro hfpf g
    exact hfpf (ψ g) (hidem g)
  · intro htriv g hg
    rw [htriv g] at hg
    exact hg.symm

/-- For an idempotent abelian map $\psi \in \mathrm{Ab}(G)$, the Yang--Baxter solution `ybe1Map ψ`
is left non-degenerate if and only if $\psi$ is fixed-point free (equivalently, $\psi = 1$ and
$\phi = \mathrm{id}_G$). -/
theorem isLeftNondegenerateYBESolution_ybe1Map_iff (hidem : ∀ g : G, ψ (ψ g) = ψ g) :
    YangBaxter.IsLeftNondegenerateYBESolution (ybe1Map ψ) ↔ ψ.IsFixedPointFree := by
  rw [YangBaxter.isLeftNondegenerateYBESolution_iff]
  constructor
  · rintro ⟨_, hbij⟩ g hg
    have hinj := (hbij 1).1
    apply hinj
    change ybe1Left ψ 1 g = ybe1Left ψ 1 1
    rw [ybe1Left, ybe1Left, (ψ.phi_eq_one_iff g).mpr hg, ψ.phi_one]
  · intro hfpf
    have htriv : ∀ g : G, ψ g = 1 :=
      (isFixedPointFree_iff_eq_one_of_idempotent ψ hidem).mp hfpf
    refine ⟨(isRightNondegenerateYBESolution_ybe1Map ψ hidem).1, fun x ↦ ?_⟩
    have hlam : YangBaxter.ybeLeft (ybe1Map ψ) x = id := by
      ext y
      change ψ x * (y * ψ y⁻¹) * ψ x⁻¹ = y
      rw [htriv x, htriv y⁻¹, htriv x⁻¹, one_mul, mul_one, mul_one]
    rw [hlam]
    exact Function.bijective_id

/-- If $\psi \in \mathrm{Ab}(G)$ is idempotent, then $\phi_n = \phi$ for every $n \ge 1$ (in
particular $\phi^2 = \phi$), so the ranges $\phi^n(G)$ and induced bracoids for $n \ge 1$ coincide.
-/
theorem phi_iter_range_eq_of_idempotent (hidem : ∀ g : G, ψ (ψ g) = ψ g)
    {n : ℕ} (hn : 1 ≤ n) :
    (phiHom (ψ.iter n)).range = (phiHom ψ).range := by
  ext y
  constructor
  · rintro ⟨⟨x⟩, rfl⟩
    refine ⟨BiSkew.of x, ?_⟩
    change ψ.phi x = (ψ.iter n).phi x
    rw [ψ.phi_iter n x, ψ.phi_iterate_of_idempotent hidem hn x]
  · rintro ⟨⟨x⟩, rfl⟩
    refine ⟨BiSkew.of x, ?_⟩
    change (ψ.iter n).phi x = ψ.phi x
    rw [ψ.phi_iter n x, ψ.phi_iterate_of_idempotent hidem hn x]

end IdempotentYBE

end Papers.arxiv_2501_17624
