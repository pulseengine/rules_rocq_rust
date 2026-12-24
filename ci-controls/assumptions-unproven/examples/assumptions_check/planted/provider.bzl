"""Planted rules that return their own RocqInfo, as a project could write them."""

load("@rules_rocq_rust//rocq/private:rocq.bzl", "RocqInfo")

def _forward(info, **changed):
    fields = {name: getattr(info, name) for name in dir(info) if name not in ("to_json", "to_proto")}
    fields.update(changed)
    return RocqInfo(**fields)

def _group_impl(ctx):
    return [_forward(ctx.attr.dep[RocqInfo], sources = depset(), own_compiled = [])]

def _unscanned_impl(ctx):
    return [_forward(ctx.attr.dep[RocqInfo], source_scans = depset())]

_ATTRS = {"dep": attr.label(providers = [RocqInfo])}

group = rule(implementation = _group_impl, attrs = _ATTRS)
unscanned = rule(implementation = _unscanned_impl, attrs = _ATTRS)
