module

public import Goldberg1984.External.SleatorTarjan1983.DynamicTrees

/-! # The paths of a forest

Facts on the path from a node to the root of its tree, for a forest whose edges lead from a level to
the next one, as those of the search for a blocking flow do. -/

@[expose] public section

namespace External.SleatorTarjan1983.Flow

variable {F : Forest} {v w x y k r : ℕ} {l : List ℕ} {lv : ℕ → ℕ}

/-- The path from `v` begins with `v`. -/
theorem path_eq_cons (h : F.IsPath v l) : ∃ t, l = v :: t := by
  cases h <;> exact ⟨_, rfl⟩

theorem path_ne_nil (h : F.IsPath v l) : l ≠ [] := by
  obtain ⟨t, rfl⟩ := path_eq_cons h
  simp

/-- The path from a node that is not a root begins with its edge. -/
theorem path_mem_dropLast_self (h : F.IsPath v l) (hv : F.parent v ≠ none) : v ∈ l.dropLast := by
  cases h with
  | root h => exact absurd h hv
  | step h rest =>
    rw [List.dropLast_cons_of_ne_nil (path_ne_nil rest)]
    exact List.mem_cons_self

/-- The end of the path is a root. -/
theorem path_parent_last (h : F.IsPath v l) (hr : l.getLast? = some r) : F.parent r = none := by
  induction h with
  | root h => simp only [List.getLast?_singleton, Option.some.injEq] at hr; exact hr ▸ h
  | step h rest ih =>
    obtain ⟨t, rfl⟩ := path_eq_cons rest
    exact ih (by simpa [List.getLast?_cons_cons] using hr)

/-- The nodes of the path but its end have an edge to their parent. -/
theorem path_parent_ne_none (h : F.IsPath v l) (hx : x ∈ l.dropLast) : F.parent x ≠ none := by
  induction h with
  | root h => simp at hx
  | step h rest ih =>
    rw [List.dropLast_cons_of_ne_nil (path_ne_nil rest), List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp [h]
    · exact ih hx

/-- When the path has an edge, `v` is not a root. -/
theorem path_parent_ne_none_self (h : F.IsPath v l) (hx : x ∈ l.dropLast) :
    F.parent v ≠ none := by
  cases h with
  | root h => simp at hx
  | step h rest => simp [h]

/-- The path does not depend on the costs. -/
theorem path_add (h : F.IsPath v l) (l' : List ℕ) (c : ℝ) : (F.add l' c).IsPath v l := by
  induction h with
  | root h => exact .root h
  | step h rest ih => exact .step h ih

theorem path_lt (h : F.IsPath v l) (hF : F.IsForest k) (hv : v < k) (hx : x ∈ l) : x < k := by
  induction h with
  | root h => rw [List.mem_singleton] at hx; exact hx ▸ hv
  | step h rest ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hv
    · exact ih (hF.lt _ _ h).2 hx

/-- The nodes after the first one of the path are the parents of the nodes before the last one. -/
theorem path_mem_tail_iff (h : F.IsPath v l) :
    x ∈ l.tail ↔ ∃ y ∈ l.dropLast, F.parent y = some x := by
  induction h with
  | root h => simp
  | @step v w l h rest ih =>
    rw [List.dropLast_cons_of_ne_nil (path_ne_nil rest), List.tail_cons]
    obtain ⟨t, rfl⟩ := path_eq_cons rest
    simp only [List.mem_cons, exists_eq_or_imp, h, Option.some.injEq, eq_comm (a := w)]
    exact or_congr_right ih

/-- The end of the path, when it is not `v`, is the parent of a node of the path. -/
theorem path_exists_parent_last (h : F.IsPath v l) (hr : l.getLast? = some r) (hv : r ≠ v) :
    ∃ y ∈ l.dropLast, F.parent y = some r := by
  rw [← path_mem_tail_iff h]
  have hr' := List.mem_of_getLast? hr
  obtain ⟨t, rfl⟩ := path_eq_cons h
  exact (List.mem_cons.1 hr').resolve_left hv

/-- A node of the path that is not `v` nor its end is both after the first one and before the
last one. -/
theorem path_mem_tail_iff_mem_dropLast (h : F.IsPath v l) (hr : l.getLast? = some r)
    (hv : x ≠ v) (hx : x ≠ r) : x ∈ l.tail ↔ x ∈ l.dropLast := by
  have h1 : x ∈ l ↔ x ∈ l.tail := by
    obtain ⟨t, rfl⟩ := path_eq_cons h
    simp [hv]
  have h2 : x ∈ l ↔ x ∈ l.dropLast := by
    conv_lhs => rw [← List.dropLast_append_getLast? r hr]
    simp [hx]
  rw [← h1, h2]

section Levels

variable (hlv : ∀ x w, F.parent x = some w → lv w = lv x + 1)
include hlv

/-- The levels of the nodes of the path are at least that of `v`. -/
theorem path_level_le (h : F.IsPath v l) (hx : x ∈ l) : lv v ≤ lv x := by
  induction h with
  | root h => rw [List.mem_singleton] at hx; exact hx ▸ le_rfl
  | step h rest ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_rfl
    · have := ih hx
      have := hlv _ _ h
      omega

/-- The nodes of the path have different levels. -/
theorem path_eq_of_level_eq (h : F.IsPath v l) (hx : x ∈ l) (hy : y ∈ l) (hxy : lv x = lv y) :
    x = y := by
  induction h with
  | root h => rw [List.mem_singleton] at hx hy; rw [hx, hy]
  | step h rest ih =>
    have h1 := hlv _ _ h
    rcases List.mem_cons.1 hx with rfl | hx' <;> rcases List.mem_cons.1 hy with rfl | hy'
    · rfl
    · have := path_level_le hlv rest hy'
      omega
    · have := path_level_le hlv rest hx'
      omega
    · exact ih hx' hy'

end Levels

end External.SleatorTarjan1983.Flow
