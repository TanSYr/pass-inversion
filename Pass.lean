import Pass.TailMargin
import Lean.Util.CollectAxioms

/-! Audit transitive axiom dependencies of the main results at build time. -/
open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for thm in #[
      ``Pass.shift_shift,
      ``Pass.recover,
      ``Pass.realize,
      ``Pass.overlap,
      ``Pass.feasible_iff,
      ``Pass.twice_cost,
      ``Pass.inverse_alt,
      ``Pass.alt_cost,
      ``Pass.sharp,
      ``Pass.isolated,
      ``Pass.scale_gap,
      ``Pass.score_iff,
      ``Pass.strict_iff,
      ``Pass.tail_recover,
      ``Pass.tail_feasible_iff,
      ``Pass.tail_alt_cost,
      ``Pass.terminal_iff,
      ``Pass.eight_four,
      ``Pass.eight_all,
      ``Pass.scale_value,
      ``Pass.contrast,
      ``Pass.margin_bound,
      ``Pass.margin_attained,
      ``Pass.tail_scale_pos,
      ``Pass.tail_margin_bound,
      ``Pass.tail_margin_attained] do
    let deps ← collectAxioms thm
    let extra := deps.filter (fun a => !allowed.contains a)
    unless extra.isEmpty do
      throwError "Unexpected assumptions in {thm}: {extra}"
    logInfo m!"Axioms checked for {thm}: {deps}"
