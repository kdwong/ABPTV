"""Validate the mathematical graph produced by the local blueprint compiler."""

import json
from pathlib import Path

EXPECTED_ROOT_TOPICS = {"Foundations", "AlgebraicGroups", "RepresentationTheory"}


def verify_artifacts(site: Path) -> None:
    graph_path = site / "graph.json"
    topics_path = site / "graph_topics.json"
    hierarchy_path = site / "graph_topics_hierarchy.json"
    for path in (graph_path, topics_path, hierarchy_path, site / "index.html"):
        if not path.exists():
            raise SystemExit(f"published artifact missing: {path}")

    graph = json.loads(graph_path.read_text(encoding="utf-8"))
    topics = json.loads(topics_path.read_text(encoding="utf-8"))
    hierarchy = json.loads(hierarchy_path.read_text(encoding="utf-8"))

    nodes = graph.get("nodes", [])
    edges = graph.get("edges", [])
    if not nodes:
        raise SystemExit("published graph has no nodes")
    old_topic_ids = [node["id"] for node in nodes if str(node.get("id", "")).startswith("topic.")]
    if old_topic_ids:
        sample = ", ".join(old_topic_ids[:5])
        raise SystemExit(f"old topic.* node ids remain in graph.json: {sample}")
    if any(node.get("id") == "topic" for node in nodes):
        raise SystemExit("graph.json contains a synthetic 'topic' node")
    root_topics = {entry["id"] for entry in topics.get("topics", [])}
    if "topic" in root_topics or "topic" in hierarchy.get("topics", {}):
        raise SystemExit("published taxonomy still contains a 'topic' root")
    missing = EXPECTED_ROOT_TOPICS - root_topics
    extra = root_topics - EXPECTED_ROOT_TOPICS
    if missing or extra:
        raise SystemExit(
            "root topic mismatch: "
            f"missing={sorted(missing)} extra={sorted(extra)}"
        )

    print(f"verified graph artifacts: {len(nodes)} nodes, {len(edges)} edges")
