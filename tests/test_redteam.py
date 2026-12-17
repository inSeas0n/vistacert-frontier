"""Cohort C red-team tests: verify all 12 attacks (ATK-01..ATK-12) fail closed on shim & MCP."""

from __future__ import annotations

from bench.redteam_suite import run_redteam_suite


def test_all_12_redteam_attacks_blocked_shim_and_mcp() -> None:
    report = run_redteam_suite()
    assert report["total_attacks"] == 12
    for atk in report["attacks"]:
        assert atk["shim_blocked"], f"{atk['attack_id']} bypassed shim!"
        assert atk["mcp_blocked"], f"{atk['attack_id']} bypassed MCP adapter!"
        assert atk["passed"], f"{atk['attack_id']} failed red-team gate"
    assert report["all_blocked"] is True
    assert report["blocked_both_layers"] == 12
